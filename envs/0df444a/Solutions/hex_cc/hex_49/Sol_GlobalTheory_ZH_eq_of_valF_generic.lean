-- Prove2me | solution 1 for GlobalTheory.ZH.eq_of_valF_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:32:28.663482+00:00
-- url     : https://prove2.me/submissions/c7b066d5-70f1-49db-99ee-a758a2a8b3e0

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} (Q : ZHPre ρ M U₀)
namespace GlobalTheory.ZH
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] (x : Sp K ⟶ X)
    (hx : ∀ w, x w = genericPoint X) {U : X.Opens} {f f' : Γ(X, U)}
    (h : ⊤ ≤ x ⁻¹ᵁ U → valF x U f = valF x U f') : f = f' := by
  by_contra h0
  have hne : ((X.basicOpen (f - f') : X.Opens) : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun h => h0 (sub_eq_zero.1 ((basicOpen_eq_bot_iff _).1 (SetLike.coe_injective h)))
  have h1 : ⊤ ≤ x ⁻¹ᵁ X.basicOpen (f - f') := fun w _ => by
    change x w ∈ X.basicOpen (f - f')
    rw [hx]
    exact (genericPoint_specializes hne.some).mem_open (X.basicOpen _).isOpen hne.some_mem
  have h2 : ⊤ ≤ x ⁻¹ᵁ U := le_preimage_mono x (X.basicOpen_le _) h1
  have hu := (le_preimage_basicOpen_iff x h2 _).1 h1
  have h3 := h h2
  rw [valF_eq_valR, valF_eq_valR, valR_eq x U h2, valR_eq x U h2] at h3
  rw [valR_eq x U h2, map_sub, h3, sub_self] at hu
  exact not_isUnit_zero hu
end GlobalTheory.ZH
