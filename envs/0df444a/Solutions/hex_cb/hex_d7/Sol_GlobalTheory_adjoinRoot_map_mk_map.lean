-- Prove2me | solution 1 for GlobalTheory.adjoinRoot_map_mk_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:41:45.103044+00:00
-- url     : https://prove2.me/submissions/dfeb8d2b-ed9b-4748-84f1-a7a219bb73e1

import Mathlib
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjoinRootMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (h f : R[X]) :
    AdjoinRoot.map g h (h.map g) dvd_rfl (AdjoinRoot.mk h f) = AdjoinRoot.mk (h.map g) (f.map g) := by
  have : (AdjoinRoot.map g h (h.map g) dvd_rfl).comp (AdjoinRoot.mk h) =
      (AdjoinRoot.mk (h.map g)).comp (Polynomial.mapRingHom g) := by
    ext <;> simp
  exact DFunLike.congr_fun this f
end GlobalTheory
