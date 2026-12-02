-- Prove2me | solution 1 for GlobalTheory.EtaProdCompare.eta_product_of_torus_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:26:18.510766+00:00
-- url     : https://prove2.me/submissions/8a55c860-03ef-4c2e-a6b3-39d4044f85a0

import Mathlib
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Definitions.hex_7b.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_EtaleProductPrimes
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ParOfTraceOne
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_7e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EtaProductOfTorusBound
import Theorems.hex_19.hex_10.Thm_GlobalTheory_EtaProdCompare_FixBound_prodBound
import Theorems.hex_08.hex_e2.Thm_GlobalTheory_EtaProdCompare_isTorusAt
import Theorems.hex_dc.hex_a0.Thm_Formalism_L2_Pj_torusAt_r
import Theorems.hex_cd.hex_d7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EtaleProductPrimes_ProdForm_prodBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaProdCompare
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EtaleProductPrimes GlobalTheory.TorusFrameRigid
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (h : LawsP T) {j i : ℕ} (η : (recB h.toLawsCore).Cusp j (wEt D j i))
namespace GlobalTheory.EtaProdCompare
theorem _root_.solution {Nc nt : ℕ} {N : ℝ} (hN : (Nc : ℝ) ≤ N) (hn : nt ≤ nTerms D)
    (H : Formalism.L2.Pj.EtProd h 5 Nc nt j i η) : EtaleProductPrimes.EtProd h N j i η := fun σ hσ k x hx => by
  obtain ⟨A, hA⟩ := H σ hσ k x hx
  exact ⟨A.T, isTorusAt A, A.s, A.s_mem, A.s_ne, FixBound.prodBound hN (by rw [torusAt_r A]; exact hn) hA⟩
end GlobalTheory.EtaProdCompare
