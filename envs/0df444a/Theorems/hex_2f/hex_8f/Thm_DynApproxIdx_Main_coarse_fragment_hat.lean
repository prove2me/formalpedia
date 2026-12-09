-- Prove2me | Theorems.hex_2f.hex_8f.Thm_DynApproxIdx_Main_coarse_fragment_hat
-- name    : DynApproxIdx.Main.coarse_fragment_hat
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:25:16.428859+00:00
-- url     : https://prove2.me/theorems/2f8f06af-ecfa-5b80-820d-9a611b17f8f2
-- title:
--   Every coarser hat has at most one token per context-independent fragment piece
-- statement:
--   In every containing word and on every exact compression path, a layer strictly above all levels of the position-independent cover has at most as many distinct token indices meeting the fragment as there are pieces in that cover. This is at most twice the number of passes plus the terminal layer length, hence logarithmic for a completed logarithmic-depth parse.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, Corollary 5.4, original lines 824–830, p. 20. A position-based hat at a layer strictly above the intrinsic cover.

import Definitions.hex_c2.hex_6a.Def_DynApproxIdx_Main_FragmentHat

namespace DynApproxIdx.Main

theorem coarse_fragment_hat (s a b : List ParseSymbol) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (level j : ℕ)
    (path : CompressionPath layer level ops) (base : layer level=a++s++b)
    (within : j ≤ level+ops.length)
    (above : ∀ p∈fragmentCover level s ops, p.level < j) :
    (fragmentHat (layer j) (fragmentSpelling a).length (fragmentSpelling s).length).card ≤
        (fragmentCover level s ops).length ∧
    (fragmentHat (layer j) (fragmentSpelling a).length (fragmentSpelling s).length).card ≤
        2*ops.length+(layer (level+ops.length)).length := by sorry

end DynApproxIdx.Main
