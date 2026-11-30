-- Prove2me | Theorems.hex_29.hex_b3.Thm_GlobalTheory_FrameMove_exists_move_core
-- name    : GlobalTheory.FrameMove.exists_move_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:34:36.23807+00:00
-- url     : https://prove2.me/theorems/29b3898c-ceba-5ea9-bfe1-8bb03065f807
-- title:
--   Frame Move: exists move core
-- statement:
--   The Frame Move construction uses the exists move core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIntegralAdelicElementExists.lean#L119-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIntegralAdelicElementExists.lean#L119-L139

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSConjGen
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OToSAlgebraMap
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralAdelicElementExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameMove
open Formalism.UG (bc cT)

theorem GlobalTheory.FrameMove.exists_move_core {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (σ : E ⊗[F] Formalism.L2.Herm.Af F →+* E ⊗[F] Formalism.L2.Herm.Af F) (J : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (G : GL (Fin n) (Formalism.L2.Herm.intAf F E))
    (hG : (intGL F E n G).val = cT σ β.val * J * β.val) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ y : GL (Fin n) (Formalism.L2.Herm.intAf F E), ∀ x ∈ Formalism.UG.UJ σ J, x ∈ St β →
      ∀ (w' : Pl E) (v : HeightOneSpectrum (𝓞 F)), w'.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal →
      (v ∉ S → redFn (β * intGL F E n y) w' x = redFn β w' x) ∧
      (v ∈ S → ∀ (i j : Fin n), ∃ s t : Formalism.L2.Herm.intAf F E, t.1 = σ s.1 ∧
        (redFn (β * intGL F E n y) w' x).val i j = resS F w' t ∧
        ∀ w : Pl E, ((redFn β w x)⁻¹).val j.rev i.rev = resS F w s) := by sorry
