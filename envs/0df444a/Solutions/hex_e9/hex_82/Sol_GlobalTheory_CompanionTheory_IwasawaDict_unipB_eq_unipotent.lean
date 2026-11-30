-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwasawaDict.unipB_eq_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:24:50.519161+00:00
-- url     : https://prove2.me/submissions/37a82393-a339-4f94-89cf-6bb9bbedd965

import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_80.hex_3e.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaDict
namespace GlobalTheory.CompanionTheory.IwasawaDict
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ),
    unipB k (Fin n) = GroundTheory.Automorphic.Iwasawa.unipotent k n := by
  intro k _ _ _ _ n
  ext g
  rw [mem_unipB k, GroundTheory.Automorphic.Iwasawa.mem_unipotent k n]
  exact and_congr_left' ⟨fun h i j hij => h i j hij, fun h i j hij => h hij⟩
end GlobalTheory.CompanionTheory.IwasawaDict
