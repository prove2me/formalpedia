-- Prove2me | Theorems.hex_2a.hex_44.Thm_GlobalTheory_ThK_Dbl_Off_par_iff
-- name    : GlobalTheory.ThK.Dbl.Off.par_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:42:08.824319+00:00
-- url     : https://prove2.me/theorems/2a44e120-5c11-563f-b891-ce03a2f550cd
-- title:
--   Off: par iff
-- statement:
--   The Off construction uses the par iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L159-L166

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}
variable {γ x : G2 σ Y} {A B : Matrix (Fin n) (Fin n) (AE F E)}

theorem GlobalTheory.ThK.Dbl.Off.par_iff (h : mat2 γ⁻¹ * dC n (AE F E) = fromRows A B) (hx : IsEmb 1 m x) {t : GL (Fin n) (AE F E)} :
    IsPar (γ * x * γ⁻¹) t ↔ A * t.1 = A ∧ B * t.1 = mat m * B := by sorry
