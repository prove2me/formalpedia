-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexb.gram_A
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:19:19.230329+00:00
-- url     : https://prove2.me/submissions/fab3294d-f93b-4d46-8ad8-451e1f11f94d

import Definitions.hex_26.hex_bf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_GramInvSmul
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_da.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_IncMInvmul
import Theorems.hex_b0.hex_ce.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_incGL_val
import Theorems.hex_ae.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_incM_cA
import Theorems.hex_34.hex_69.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_incM_dbl
import Theorems.hex_c1.hex_2a.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mulT
import Theorems.hex_f9.hex_51.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_incM_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
theorem solution {J : Matrix (Fin n) (Fin n) E} {b : GL (Fin n ⊕ Fin n) E} {G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E}
    (h : b.1ᵀ * dbl J * b.1.map σ = G) :
    (incGL (F := F) b).1ᵀ * dbl (incM F J) * (incGL b).1.map (cA σ) = incM F G := by
  rw [incGL_val, incM_cA, ← incM_dbl, ← incM_tr, ← incM_mulT, ← incM_mulT, h]
