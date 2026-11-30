-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.isAddFundamentalDomain_vecDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:04:05.61616+00:00
-- url     : https://prove2.me/submissions/c47ffe4a-f9e1-4c95-b160-ddc4bd7dcfb2

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain
import Theorems.hex_7b.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_existsUnique_vadd_mem_vecDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution :
    IsAddFundamentalDomain (vecLattice K ι) (vecDomain K ι) (vecMeasure K ι) :=
  IsAddFundamentalDomain.mk' measurableSet_vecDomain.nullMeasurableSet
    existsUnique_vadd_mem_vecDomain
end GroundTheory.Automorphic.FourierWhittaker
