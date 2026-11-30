-- Prove2me | solution 1 for Formalism.BasicNotions.InLoc.map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:35:09.782793+00:00
-- url     : https://prove2.me/submissions/35ed3c64-23b6-48ad-a632-e18be98960c6

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace InLoc
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V W : Type} [AddCommGroup V] [Module (𝓞 K) V]
    [AddCommGroup W] [Module (𝓞 K) W] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (ψ : V →ₗ[𝓞 K] W)
    (hψ : Function.Injective ψ) (A : Submodule (𝓞 K) V) (x : V) :
    InLoc w (A.map ψ) (ψ x) ↔ InLoc w A x := by
  constructor
  · rintro ⟨s, hs, y, hy, h⟩
    rw [← map_smul] at h
    exact ⟨s, hs, hψ h ▸ hy⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, s • x, h, map_smul _ _ _⟩
end InLoc
end Formalism.BasicNotions
