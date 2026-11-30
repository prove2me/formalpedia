-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tieHyp_sameButT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:51.742527+00:00
-- url     : https://prove2.me/submissions/74e43f65-89a4-4a5a-976b-7654cf6b55fc

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_56.hex_35.Thm_Formalism_MainNotions_Inhab_tie_invariance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} {gatT : GatTies D} {gatT' : GatTies D'} {L0 : SizeData₂ D} {L0' : SizeData₂ D'}
    {kapI : KapI} {ep : ℕ → ℕ} (H : TieHyp gatT L0 kapI ep) (H' : TieHyp gatT' L0' kapI ep) (K : G.Consts) (Cr : ℝ)
    (Λ : LatIn D) (Λ' : LatIn D') (hA : allOf (instW L0 kapI ep) = allOf (instW L0' kapI ep)) :
    (∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      ∀ j p e, (H.L K Cr Λ).wPart j t p e = (H'.L K Cr Λ').wPart j t' p e) ∧
    ∀ p : ℕ, p.Prime → gainTot (H.L K Cr Λ) p = gainTot (H'.L K Cr Λ') p ∧ ioTot (H.L K Cr Λ) p = ioTot (H'.L K Cr Λ') p ∧
      ((p : ℝ) ≤ L0'.sc.X'' D'.R.n → TTwVals (H.L K Cr Λ) p = TTwVals (H'.L K Cr Λ') p) := by
  have h := tie_invariance L0 L0' (instW L0 kapI ep) (instW L0' kapI ep) K
    {p | NoGain (instW L0 kapI ep) K Cr p} {p | NoGain (instW L0' kapI ep) K Cr p}
    Λ.len Λ'.len H.hw H'.hw H.hg H'.hg H.hu H'.hu hA
  have hX : L0.sc.X'' D.R.n = L0'.sc.X'' D'.R.n := congrArg GAll.Xpp hA
  refine ⟨h.1, fun p hp => ⟨(h.2 p hp).1, (h.2 p hp).2.1, fun hle => (h.2 p hp).2.2 ?_⟩⟩
  exact ⟨fun _ => Or.inl hle, fun _ => Or.inl (hX ▸ hle)⟩
end Formalism.MainNotions.Inhab
