-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TempRes.iSup_eigenspace_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:39:14.423512+00:00
-- url     : https://prove2.me/submissions/cb9776e5-9a64-4537-8a0b-b7789f3df2dd

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Module
open PositivityTheory.Pf1.CLGD.DescRes LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TempRes
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.CompanionTheory.TempRes
theorem _root_.solution {f : End ℂ V} (hf : f.IsSemisimple) : ⨆ α, f.eigenspace α = ⊤ := by
  have h := Module.End.iSup_maxGenEigenspace_eq_top f
  simp_rw [hf.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at h
  exact h
end GlobalTheory.CompanionTheory.TempRes
