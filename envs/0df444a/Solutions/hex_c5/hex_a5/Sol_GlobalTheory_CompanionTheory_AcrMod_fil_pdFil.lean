-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AcrMod.fil_pdFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:44:34.112687+00:00
-- url     : https://prove2.me/submissions/e7f19f70-1c90-4349-a01e-3d287f64cb40

import Mathlib
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Theorems.hex_72.hex_dc.Thm_GlobalTheory_CompanionTheory_AcrMod_fil_mono
import Theorems.hex_5a.hex_6c.Thm_CrystallineSemistableComparison_PAlg_dpow_dxi
import Theorems.hex_68.hex_67.Thm_CrystallineSemistableComparison_PAlg_dpow_mem_fil
import Theorems.hex_b1.hex_e2.Thm_CrystallineSemistableComparison_RL_filtration_multiplicative
import Theorems.hex_e5.hex_76.Thm_GlobalTheory_CompanionTheory_ExpandKer_fil_anti
import Theorems.hex_72.hex_04.Thm_GlobalTheory_CompanionTheory_PDMap_dpow_mem_fil
import Theorems.hex_e1.hex_24.Thm_GlobalTheory_CompanionTheory_PDMap_fil_anti
import Theorems.hex_79.hex_da.Thm_GlobalTheory_LogCris_fil_anti
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AcrMod
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)
namespace GlobalTheory.CompanionTheory.AcrMod
theorem _root_.solution (r : ℕ) : fil (A.pdFil n) r = A.Fil n r := by
  refine le_antisymm ?_ ?_
  · have hprod : ∀ L : List (ℕ × A.Acr n), (∀ p ∈ L, p.2 ∈ A.Fil n 1) →
        (L.map fun p => (A.pdFil n).dpow p.1 p.2).prod ∈ A.Fil n (L.map Prod.fst).sum := by
      intro L
      induction L with
      | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil, List.sum_nil]
        rw [(RL.filtration_multiplicative A).2.2.2.2.2.2.1 n]
        trivial
      | cons p L ih =>
        intro hL
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact (RL.filtration_multiplicative A).2.2.2.2.2.2.2 n _ _ (Ideal.mul_mem_mul
          (A.dpow_mem_fil n p.1 (hL p (by simp))) (ih fun q hq => hL q (by simp [hq])))
    refine Ideal.span_le.2 ?_
    rintro _ ⟨L, h1, h2, rfl⟩
    exact fil_mono A n h2 (hprod L h1)
  · rw [PAlg.Fil, Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [← A.dpow_dxi n k]
    have h1 : A.dxi n 1 ∈ A.Fil n 1 := Ideal.subset_span ⟨1, le_rfl, rfl⟩
    exact GlobalTheory.CompanionTheory.PDMap.fil_anti (A.pdFil n) hk (GlobalTheory.CompanionTheory.PDMap.dpow_mem_fil (A.pdFil n) h1 k)
end GlobalTheory.CompanionTheory.AcrMod
