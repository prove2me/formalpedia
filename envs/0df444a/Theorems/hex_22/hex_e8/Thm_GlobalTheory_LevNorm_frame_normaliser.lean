-- Prove2me | Theorems.hex_22.hex_e8.Thm_GlobalTheory_LevNorm_frame_normaliser
-- name    : GlobalTheory.LevNorm.frame_normaliser
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T04:27:36.32264+00:00
-- url     : https://prove2.me/theorems/22e801af-c543-5cf5-8ff1-5215b405a4d3
-- title:
--   Lev Norm: frame normaliser
-- statement:
--   The Lev Norm construction uses the frame normaliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SettingNormaliser.lean#L43-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SettingNormaliser.lean#L43-L161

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
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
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

theorem GlobalTheory.LevNorm.frame_normaliser (I : AutInst) (g : ℕ) (hg : g ≠ 1) {ρ κ : ℕ} (hn : I.n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (hκ : 2 ≤ κ)
    (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (hβ : IsFrame β I.L)
    (Z : PlaceSys (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) (Formalism.L2.Herm.intAf I.F I.E) (Pl I.E) (fun Q => kP Q) (fun Q => resS I.F Q))
    (Pg : Finset (Pl I.E)) (hdiv : ∀ PP ∈ Pg, (g : 𝓞 I.E) ∈ PP.asIdeal)
    (hT : ∀ Q ∈ Pg, ∀ Q' ∈ Pg, sigA I (Z.e Q) ≠ Z.e Q')
    (hun : ∀ Q, sigA I (Z.e Q) = Z.e Q → ∃ δ : Formalism.L2.Herm.intAf I.F I.E, resS I.F Q (δ - sigInt I δ) ≠ 0)
    (ψ : ∀ PP : Pl I.E, AddChar (kP PP) ℂ) (hψ : ∀ Q ∈ Pg, ψ Q ≠ 1) (a : ∀ PP : Pl I.E, Fin I.n → Fin I.n → kP PP)
    (ha : ∀ PP ∈ Pg, ∀ i j, symEdge ρ κ i j → a PP i j ≠ 0) (K : Set I.Gf) (χ : I.Gf → ℂ)
    (hK : ∀ x : I.Gf, (x ∈ K ↔ (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) ∈ St β ∧
          ∀ PP ∈ Pg, redFn β PP x ∈ unipSym (kP PP) I.n ρ κ) ∧
        (x ∈ K → χ x = ∏ PP ∈ Pg, ψ PP (edgeVal ρ κ (a PP) (redFn β PP x))))
    (y : I.Gf) (hy : ∀ x, (x ∈ K ↔ y * x * y⁻¹ ∈ K) ∧ (x ∈ K → χ (y * x * y⁻¹) = χ x)) :
    ∃ z ∈ Subgroup.center I.Gf, ∃ c : Formalism.L2.Herm.intAf I.F I.E, c * sigInt I c = 1 ∧
      (∀ N : ℕ, Nat.Coprime N g → ZMod' I N (1 - c.1)) ∧
      ∀ (d : I.Gf) (x : GL (Fin I.n) (Formalism.L2.Herm.intAf I.F I.E)),
        frGL β x = (d : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) →
        (∀ i j, ZMod' I g (((x : Matrix (Fin I.n) (Fin I.n) (Formalism.L2.Herm.intAf I.F I.E)) - midDiag I.n ρ κ 1 c) i j).1) →
        d⁻¹ * (z⁻¹ * y) ∈ K := by sorry
