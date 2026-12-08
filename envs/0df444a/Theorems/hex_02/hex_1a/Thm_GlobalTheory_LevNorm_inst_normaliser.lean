-- Prove2me | Theorems.hex_02.hex_1a.Thm_GlobalTheory_LevNorm_inst_normaliser
-- name    : GlobalTheory.LevNorm.inst_normaliser
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T04:27:56.348865+00:00
-- url     : https://prove2.me/theorems/021ac95f-8414-54c3-b629-a30f170850c4
-- title:
--   Lev Norm: inst normaliser
-- statement:
--   The Lev Norm construction uses the inst normaliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SettingNormaliser.lean#L186-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SettingNormaliser.lean#L186-L246

import Mathlib
import Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdPlaces
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_3a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupConjugateTransposeMatrixStatement
import Definitions.hex_af.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarComplementFrameDiagModConductorStatement
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegerSubConjNotMemSelfConjugatePlaceStatement
import Definitions.hex_99.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlacesPairwiseNotConjugateStatement
import Definitions.hex_f8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SettingNormaliser
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis Formalism.UG
open Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar kField

theorem GlobalTheory.LevNorm.inst_normaliser (D : D7) (hρ : 1 ≤ D.R.rS) (I : AutInst) (hI : I = instOf D) (g : ℕ) (hg' : g = D.host.g 0 * D.host.g 1)
    (e0 f0 : Fin D.R.rS → VA I) (z0 : VA I) (bw bwd : Fin D.R.k → VA I) (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)
    (hF : IsRefFrame I g e0 f0 z0 bw bwd ew) (hn : I.n = D.R.r) (psiEf : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F → ℂ)
    (hadd : ∀ x y, psiEf (x + y) = psiEf x * psiEf y) (hint : ∀ x ∈ IntAf I.F I.E, psiEf x = 1)
    (hrat : ∀ x : I.E, psiEf (Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) x) * psiEinf I x = 1) (y : I.Gf)
    (hy : ∀ x, (x ∈ K2set I g e0 z0 bw ↔ y * x * y⁻¹ ∈ K2set I g e0 z0 bw) ∧ (x ∈ K2set I g e0 z0 bw →
      star (chi2f I psiEf g e0 f0 z0 bw bwd (y * x * y⁻¹)) = star (chi2f I psiEf g e0 f0 z0 bw bwd x))) :
    ∃ β, IsLiftFrame I g (flagVec e0 f0 z0 bw bwd) β ∧
      ∃ z ∈ Subgroup.center I.Gf, ∃ c : Formalism.L2.Herm.intAf I.F I.E, c * sigInt I c = 1 ∧
      (∀ N : ℕ, Nat.Coprime N g → ZMod' I N (1 - c.1)) ∧
      ∀ (d : I.Gf) (x : GL (Fin I.n) (Formalism.L2.Herm.intAf I.F I.E)),
        frGL β x = (d : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) →
        (∀ i j, ZMod' I g (((x : Matrix (Fin I.n) (Fin I.n) (Formalism.L2.Herm.intAf I.F I.E)) - midDiag I.n D.R.rS D.R.k 1 c) i j).1) →
        d⁻¹ * (z⁻¹ * y) ∈ K2set I g e0 z0 bw := by sorry
