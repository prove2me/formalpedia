-- Prove2me | Theorems.hex_43.hex_1c.Thm_GlobalTheory_ThK_Dbl_Box_D_box
-- name    : GlobalTheory.ThK.Dbl.Box.D_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:18.798324+00:00
-- url     : https://prove2.me/theorems/431cd4ef-d129-578e-8f07-19255e3911f3
-- title:
--   Box: D box
-- statement:
--   The Box construction uses the D box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinC.lean#L127-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinC.lean#L127-L158

import Mathlib
import Definitions.hex_b7.hex_ef.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinV
import Definitions.hex_ad.hex_c3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecondFromFirstStatement
import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Definitions.hex_df.hex_a6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinC
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}
variable {A : Spc F E m} {Y : Spc F E n} {B : Base F E}
  {d' : Darboux (symp (R := AF F) (cA σ) (-1) (incM F A.J) (incM F Y.J)) κ}
  {dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F A.J) (dbl (incM F Y.J))) (κ ⊕ κ)}
  {om : G2 σ Y →* Module.End ℂ ((κ ⊕ κ → AF F) → ℂ)} {K : Subgroup (G2 σ Y)}

theorem GlobalTheory.ThK.Dbl.Box.D_box (hψ : IsStd B.ψ) (hd : IsDblCoord (cA σ) (-1) (incM F A.J) (incM F Y.J) d' dd) {u₁ u₂} (h1 : At (evI F) u₁)
    (h2 : At (evI F) u₂) (f₁ f₂ : SInf F κ) {g₁ g₂} (s1 : g₁ ∈ SB (κ → Af F)) (s2 : g₂ ∈ SB (κ → Af F)) :
    D (dd.e (Matrix.fromCols u₁ u₂)) (boxFun (pureA F f₁ g₁) (star (pureA F f₂ g₂))) =
      boxFun (pureA F (dd0 (d'.e u₁) f₁) g₁) (star (pureA F f₂ g₂)) + boxFun (pureA F f₁ g₁) (star (pureA F (dd0 (d'.e u₂) f₂) g₂)) := by sorry
