-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.fv_te_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:46:28.990854+00:00
-- url     : https://prove2.me/submissions/c4b60703-b931-4fba-b9c6-b909989d4b3d

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Theorems.hex_25.hex_5e.Thm_GlobalTheory_Mem_Col2_TDat_fv_mk
import Theorems.hex_9e.hex_4b.Thm_GlobalTheory_Mem_Col2_TDat_fv_ne_zero
import Theorems.hex_33.hex_34.Thm_GlobalTheory_Mem_Col2_TDat_te_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.Col2
theorem _root_.solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
    {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T →
    (∀ P c (x : A.N c.1 (S.rep c)), A.fv P c (Submodule.Quotient.mk x) = A.f c.1 (S.rep c) P x) ∧
    (∀ P c, A.fv P c ≠ 0) ∧ ∀ P c, A.te T P c ≠ 0 :=
  fun A _ _ h => ⟨A.fv_mk h, A.fv_ne_zero h, A.te_ne_zero h⟩
end GlobalTheory.Mem.Col2
