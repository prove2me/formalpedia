-- Prove2me | solution 1 for Formalism.MainNotions.ChainTied.core_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:01.539052+00:00
-- url     : https://prove2.me/submissions/3c267962-56ba-48cd-a9d7-a72b16ed62d1

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_25.hex_bb.Def_Formalism_SizeWindowBrackets_SChain
import Definitions.hex_4b.hex_9e.Def_Formalism_SizeWindowBrackets_GaloisToProductIsIso
import Definitions.hex_f2.hex_51.Def_Formalism_SharpRestriction_GlobalSchurBounds_TieGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr
  Formalism.LFunctionChainParameters.LChain Formalism.LFunctionChainParameters.LHost
namespace Formalism.MainNotions
namespace ChainTied
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {eD eL K cHH eK CL x : ℝ}
    (hF : ∀ i : Fm.Ix x, HostFacts (arithOf (Fm.D x i).host.toHostRaw))
    (h : ChainTied Fm eD eL K cHH eK CL x) : ChainCore eD eL K cHH eK CL eps x := by
  obtain ⟨i0, m, f, pt, av, bv, Top, iT, Dd, C, Xpp, ell, N, TT, T2, a, w, eT, eP, η, X', θ,
    -, -, -, -, h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨(Fm.D x i0).R.A, inferInstance, inferInstance, inferInstance, fun u0 => (Fm.D x (pt u0)).what₂.Word,
    fun _ => inferInstance, fun _ => inferInstance, Top, iT, m, f, Dd, C, Xpp, _, ell, N, TT, T2, a, w,
    eT, eP, η, X', θ, h1, h2, h3, h4, h5, hF i0, h7, h8, h9, h10, h11, h12, h13⟩
end ChainTied
end Formalism.MainNotions
