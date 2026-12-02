-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.IntWittAlg.hform_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:48.961667+00:00
-- url     : https://prove2.me/submissions/de0ec0ee-e5e0-4afb-8acb-7a2fbbdd34ca

import Mathlib
import Definitions.hex_34.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittSt
import Definitions.hex_29.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (O : Subring S)
variable (s : S →+* S) (hsO : ∀ z ∈ O, s z ∈ O)
include hsO
namespace Formalism.L2.SG.Pf.NcS.IntWittAlg
theorem _root_.solution {n : ℕ} (J : Matrix (Fin n) (Fin n) S) (hJ : ∀ i j, J i j ∈ O) (x y : Fin n → S)
    (hx : ∀ k, x k ∈ O) (hy : ∀ k, y k ∈ O) : hform s J x y ∈ O :=
  O.sum_mem fun i _ => O.sum_mem fun j _ => O.mul_mem (O.mul_mem (hsO _ (hx i)) (hJ i j)) (hy j)
end Formalism.L2.SG.Pf.NcS.IntWittAlg
