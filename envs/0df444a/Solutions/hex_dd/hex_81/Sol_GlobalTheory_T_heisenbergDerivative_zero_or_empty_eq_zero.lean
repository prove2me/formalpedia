-- Prove2me | solution 1 for GlobalTheory.T.heisenbergDerivative_zero_or_empty_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:21.746342+00:00
-- url     : https://prove2.me/submissions/29d85e23-ae1e-42d4-bfdc-b9efee1e6666

import Mathlib
import Definitions.hex_b7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeZeroOrEmptyEqZero
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_42.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeZeroOrEmptyEqZeroStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_dc.hex_5b.Thm_GlobalTheory_HeisDerivZero_actsD_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ)
    (g h : SInf F (Fin n × Fin d)) (u : Matrix (Fin n) (Fin d) (AE F E)),
    ActsD (evI F) (M.heisLine ψ u) g h → (g = 0 ∨ IsEmpty (Fin n × Fin d)) → h = 0 := by
  first | exact @GlobalTheory.HeisDerivZero.actsD_eq_zero | exact GlobalTheory.HeisDerivZero.actsD_eq_zero | (intros; apply GlobalTheory.HeisDerivZero.actsD_eq_zero <;> assumption)
end _root_.GlobalTheory.T
