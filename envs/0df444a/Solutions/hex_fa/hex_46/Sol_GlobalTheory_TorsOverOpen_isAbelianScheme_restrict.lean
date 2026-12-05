-- Prove2me | solution 1 for GlobalTheory.TorsOverOpen.isAbelianScheme_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:11.579687+00:00
-- url     : https://prove2.me/submissions/b613b17c-22d1-49e7-ac39-b801ef328094

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionFiniteFlatIff
import Definitions.hex_0c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndFlatMulAbelianSchemeStatement
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_ce.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorsOverOpen
open GlobalTheory.TorsionRepresent GlobalTheory.IndefiniteRowSideFullHecke.FlatTorsionIsomorphism
theorem solution {S : Scheme.{0}} (G : Over S) [GrpObj G] (hG : IsSemiAbelian G) (W : S.Opens)
    (hp : IsProper (G.hom ∣_ W)) : IsAbelianScheme ((Over.pullback W.ι).obj G) := by
  have := hG.comm
  have := hG.smooth
  have := hG.geomConnected
  have hr := isPullback_morphismRestrict G.hom W
  refine ⟨inferInstance, inferInstanceAs (Smooth (pullback.snd G.hom W.ι)), ?_,
    inferInstanceAs (GeometricallyConnected (pullback.snd G.hom W.ι))⟩
  change IsProper (pullback.snd G.hom W.ι)
  rw [← hr.flip.isoPullback_inv_snd]
  infer_instance
