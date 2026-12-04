-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.superDiag_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:01:25.763481+00:00
-- url     : https://prove2.me/submissions/93d8476d-7e39-4f5f-863b-6a275f9be6ac

import Mathlib
import Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
import Definitions.hex_66.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
theorem solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (x : GL (Fin n) R) :
    superDiag (Matrix.GeneralLinearGroup.map f x) = f (superDiag x) := by
  simp only [superDiag, map_sum]
  rfl
