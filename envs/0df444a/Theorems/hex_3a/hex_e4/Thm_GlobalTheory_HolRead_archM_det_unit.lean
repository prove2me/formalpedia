-- Prove2me | Theorems.hex_3a.hex_e4.Thm_GlobalTheory_HolRead_archM_det_unit
-- name    : GlobalTheory.HolRead.archM_det_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:51:27.885889+00:00
-- url     : https://prove2.me/theorems/3ae4d2af-9772-5b17-9dc4-72c321e47b8a
-- title:
--   Hol Read: arch M det unit
-- statement:
--   The Hol Read construction uses the arch M det unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDictionaryExistsGoodEmbedding.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDictionaryExistsGoodEmbedding.lean#L22-L24

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOfCountableCommutatorsUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDictionaryExistsGoodEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead
variable {D : D7}

theorem GlobalTheory.HolRead.archM_det_unit (V : HSp D) (th : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (g : GA D V) :
    IsUnit (archM V th g).det := by sorry
