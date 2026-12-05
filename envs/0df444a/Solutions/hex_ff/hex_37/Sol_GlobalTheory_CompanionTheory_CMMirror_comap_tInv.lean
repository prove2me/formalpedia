-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CMMirror.comap_tInv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:43:19.744391+00:00
-- url     : https://prove2.me/submissions/e5fd6efd-edd7-4c41-8b70-5612259fb103

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_CompanionTheory_CMMirror_map_mem_stab
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_mem_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (s : Set ι) : (stab 𝔸[E] s).comap (tInv.comp (mpp F E ι)) = stab (AE F E) sᶜ := by
  ext g
  rw [Subgroup.mem_comap, MonoidHom.comp_apply, tInv_mem_stab, map_mem_stab]
