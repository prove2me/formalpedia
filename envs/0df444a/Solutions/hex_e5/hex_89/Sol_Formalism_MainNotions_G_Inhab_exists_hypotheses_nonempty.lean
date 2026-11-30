-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.exists_hypotheses_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:30.834634+00:00
-- url     : https://prove2.me/submissions/455b13bb-da4d-463c-ae1c-e4094526e2f4

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Theorems.hex_f1.hex_b6.Thm_Formalism_MainNotions_G_Inhab_exists_admissible_setting
import Theorems.hex_f0.hex_ea.Thm_Formalism_MainNotions_G_Inhab_lpprime_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (D : D7) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m S Dd : ℕ) (hm : 1 ≤ m) :
    ∃ (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t Sv : Fin G.P.nV → ℕ) (cStar : ℕ) (κ : Fin G.P.nV → ℝ),
      Formalism.MainNotions.SelectionLemmas.admitted D G ∧ VV.Nonempty ∧ 1 ≤ m ∧ (∀ v ∈ VV, Sv v ≤ S) ∧
      ∀ v ∈ VV, LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w
        G.P.r (G.P.lam0 v) (t v) Dd (κ v) cStar := by
  obtain ⟨G, hG, -, hA⟩ := exists_admissible_setting D p hp h5
  refine ⟨G, Finset.univ, fun _ => 0, fun _ => 0, 4 * (Dd + 1), fun _ => 1, hA,
    ⟨⟨0, hG⟩, Finset.mem_univ _⟩, hm, fun _ _ => Nat.zero_le _, fun v _ => ?_⟩
  exact lpprime_one p _ _ _ _ _ _ _ _ _ le_rfl
end Formalism.MainNotions.G.Inhab
