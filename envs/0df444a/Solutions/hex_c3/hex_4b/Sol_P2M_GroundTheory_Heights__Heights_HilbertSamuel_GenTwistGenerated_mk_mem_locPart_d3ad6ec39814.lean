-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:19:18.778749+00:00
-- url     : https://prove2.me/submissions/1c3e7678-6304-429f-984b-80f26fee0cb9

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
theorem _root_.solution {T : Submonoid (MRingOver S ι)} {c : K → ℤ} (m : MRingOver S ι ⧸ V) (t : T)
    (a : K → ℕ) (ht : IsMultiHomog (t : MRingOver S ι) a)
    (hm : m ∈ KH.quotPart S V (c + fun k => (a k : ℤ))) :
    LocalizedModule.mk m t ∈ KH.locPart ι (KH.quotPart S V) T c :=
  Submodule.subset_span ⟨m, t, a, ht, hm, rfl⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
