-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.comap_tInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:18.303845+00:00
-- url     : https://prove2.me/submissions/4386513a-de1e-47b0-9025-efff75721df9

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_CompanionTheory_CMMirror_map_mem_stab
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_mem_stab
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp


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
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (s : Set ι) : (stab 𝔸[E] s).comap (tInv.comp (mpp F E ι)) = stab (AE F E) sᶜ := by
  ext g
  rw [Subgroup.mem_comap, MonoidHom.comp_apply, tInv_mem_stab, map_mem_stab]
end GlobalTheory.CompanionTheory.CMMirror
