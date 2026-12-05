-- Prove2me | solution 1 for GlobalTheory.WeylLatDualProof.mainProof
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:17:56.593503+00:00
-- url     : https://prove2.me/submissions/9d1f3cdc-5723-4723-8078-9387b1d6a51b

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_7f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingIdentityStatement
import Definitions.hex_e8.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualBasesColProdStatement
import Definitions.hex_62.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMinorsIffBasisStatement
import Definitions.hex_ca.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDeXExpandStatement
import Definitions.hex_8b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMemIffStatement
import Definitions.hex_ce.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MainProof
import Theorems.hex_0a.hex_c1.Thm_GlobalTheory_T_columnMinorProducts_fock_reproducing_identity
import Theorems.hex_8b.hex_95.Thm_GlobalTheory_T_comb_mem_iff_alt
import Theorems.hex_30.hex_8a.Thm_GlobalTheory_T_dual_bases_colProd_alt
import Theorems.hex_92.hex_b1.Thm_GlobalTheory_T_integral_minors_iff_basis_alt
import Theorems.hex_0e.hex_5e.Thm_GlobalTheory_T_phi_DeX_expand_alt
import Theorems.hex_fb.hex_9d.Thm_GlobalTheory_WeylLatDualProof_colLen_le_of_rowLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualProof
theorem solution : WeylLatticeDuality.Stmt := by
  intro p _ Lt T _ _ e he N nu ν hrow hzero φ
  classical
  have hY : ∀ s, (nu s).colLen 0 ≤ N := fun s => colLen_le_of_rowLen (hzero s N le_rfl)
  have hν : ∀ s, ν (e s) = fun r : Fin N => (nu s).rowLen r := fun s => funext fun r => (hrow s r).symm
  choose ι hι hdec b g c d Nc hNc h1 h2 h3 h4 h5 using fun s => GlobalTheory.T.dual_bases_colProd_alt GlobalTheory.T.columnMinorProducts_fock_reproducing_identity N (nu s) (hY s)
  rw [GlobalTheory.T.integral_minors_iff_basis_alt p Lt N nu hY ι b c d h1 h2 φ]
  have hfun : (fun y : T → Matrix (Fin N) (Fin N) ℂ_[p] =>
      φ (WeylLatticeDuality.DeX N nu fun s => WeylLatticeDuality.colsOf (y (e s)))) = fun y =>
        ∑ κ : (∀ s, ι s), φ (MvPolynomial.map (algebraMap ℚ ℂ_[p])
            (∏ s, MvPolynomial.rename (sig N s) (b s (κ s)))) *
          ∏ s, MvPolynomial.eval (fun k : Fin N × Fin N => y (e s) k.1 k.2)
            (MvPolynomial.map (algebraMap ℚ ℂ_[p]) (g s (κ s))) :=
    funext fun y => GlobalTheory.T.phi_DeX_expand_alt p Lt T e N nu hY ι b g c h1 h3 φ y
  rw [hfun, GlobalTheory.T.comb_mem_iff_alt p Lt T e he N ν ι b g Nc hNc h4 (fun s => by rw [hν s]; exact h5 s)]
