-- Prove2me | Theorems.hex_0e.hex_8b.Thm_PositivityTheory_Groth_GrothendieckPhiBijection_ell_prod
-- name    : PositivityTheory.Groth.GrothendieckPhiBijection.ell_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:32:35.954216+00:00
-- url     : https://prove2.me/theorems/0e8b3375-cc71-5d57-b208-37d0a64895b0
-- title:
--   Grothendieck Phi Bijection: ell prod
-- statement:
--   The Grothendieck Phi Bijection construction uses the ell prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/PhiZAux.lean#L177-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/PhiZAux.lean#L177-L190

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_71.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistInjectiveStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_b5.hex_4e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_PhiZAux
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.GrothendieckPhiBijection
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical

theorem PositivityTheory.Groth.GrothendieckPhiBijection.ell_prod (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hj : LSegJacquet k) (hJ : JCls k) (hAlt : AltSum k)
    (Lseg : Segment k → IrrGL k) (hL : ∀ Δ, IsLSeg Δ (Lseg Δ).rep) (Δ : Segment k) {h N : ℕ}
    (Γ : Fin h → Segment k) (hd : ∑ a, (Lseg (Γ a)).1 = N) :
    ell Δ (cl0 (prodIrr (fun a => Lseg (Γ a)) hd)) =
      if Finset.univ.val.map Γ = {Δ} then (-1) ^ (Δ.len - 1) else 0 := by sorry
