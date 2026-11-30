-- Prove2me | solution 1 for GlobalTheory.AbelianLetters.exists_ratio_valR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:45.253847+00:00
-- url     : https://prove2.me/submissions/eaa33438-7cf9-4f6e-a801-6db8f5f9c416

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_7e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCharacterRatioExpMul
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbelianLetters
namespace GlobalTheory.AbelianLetters
theorem _root_.solution {A : Type} [CommRing A] [IsLocalRing A] {X : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
    {ε : K → ℤ} (hL : L.IsLB) {φ φ' : K → (Sp A ⟶ X)} (e : φ = φ') (t : LB.Gen (LB.LinComb L φ ε))
    (t' : LB.Gen (LB.LinComb L φ' ε)) (ht : t.IsGen) (ht' : t'.IsGen) :
    ∃ a : Γ(Sp A, ⊤)ˣ, (∀ z J, Good L z J → val t (𝟙 _) z J = gm (𝟙 _) z ⊤ a * val t' (𝟙 _) z J) ∧
      ∀ j, ⊤ ≤ LB.wchart L φ j → valR (𝟙 (Sp A)) (LB.wchart L φ j) (t.s j).val =
        valR (𝟙 (Sp A)) ⊤ a.val * valR (𝟙 (Sp A)) (LB.wchart L φ' j) (t'.s j).val := by
  subst e
  obtain ⟨a, ha⟩ := TorusCoord.exists_ratio hL (fun _ _ _ => rfl) t ht t' ht'
  refine ⟨a, fun z J hJ => ha _ _ z J hJ, fun j hj => ?_⟩
  obtain ⟨J, hJ⟩ := TorusCoord.exists_good' hL (cpt A)
  apply toStkA_injective
  have hm : (𝟙 (Sp A) : Sp A ⟶ Sp A) (cpt A) ∈ LB.wchart L φ j := hj (x := cpt A) trivial
  rw [map_mul, toStkA_valR _ ⊤ _ le_rfl, toStkA_valR _ (LB.wchart L φ j) _ hj (t.s j),
    toStkA_valR _ (LB.wchart L φ j) _ hj (t'.s j), ← Units.val_mul,
    gen_trans ht _ _ hm (hJ.mem φ _), gen_trans ht' _ _ hm (hJ.mem φ _), mul_left_comm]
  exact congrArg (fun q => Units.val (_ * q)) (ha _ _ _ J hJ)
end GlobalTheory.AbelianLetters
