-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Scale.mass_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:14:48.102777+00:00
-- url     : https://prove2.me/submissions/13d0c479-237e-43b4-84a8-f97eaa28e9f6

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_bc.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScaling
import Theorems.hex_8a.hex_f4.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_mass_of_subgroup
import Theorems.hex_97.hex_d6.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_isOpen_denSub
import Theorems.hex_c1.hex_43.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_denI_ne_bot
import Theorems.hex_ab.hex_56.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_mem_denI_iff_sub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Scale
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.Scale
theorem _root_.solution [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F))
    (hlf : lf.IsAddHaarMeasure) (h1 : lf (Oh F) = 1) (b : F) :
    lf {x | x ∈ Oh F ∧ algebraMap F (A F) b * x ∈ Oh F} = ((den b : ℝ≥0∞))⁻¹ :=
  mass_of_subgroup lf hlf h1 (denSub b) (isOpen_denSub b) (fun _ hx => hx.1) (denI b)
    (mem_denI_iff_sub b) (denI_ne_bot b)
end GlobalTheory.CompanionTheory.SW.Core.Scale
