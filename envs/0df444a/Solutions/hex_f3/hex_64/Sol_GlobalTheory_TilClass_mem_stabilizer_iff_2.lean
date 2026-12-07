-- Prove2me | solution 2 for GlobalTheory.TilClass.mem_stabilizer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:12.710585+00:00
-- url     : https://prove2.me/submissions/8871ab19-fff8-4eec-9c4c-6b0994293298

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Theorems.hex_a0.hex_e3.Thm_GlobalTheory_TilClass_exists_ext_level
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_94.hex_68.Thm_GlobalTheory_Mem_Col2_tilFr_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {X : Fields} {Pr : Primes X} (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) {N n : ℕ} (hN : N = n + 1)
  {Q : Finset (HeightOneSpectrum (𝓞 X.E))} (hQ : ∀ P : Q, Pr.piT u ∉ P.1.asIdeal)
  {Λ : LevFam X.E X.K N Pr.vGs} {Θ : LevQFam X.E X.K N Q} {Λ' : LevFam X.E X.K n Pr.vGs} {Θ' : LevQFam X.E X.K n Q}
include hX hPr hQ
variable (hΛ : ∀ h, extGH hN h ∈ Λ.grp ↔ h ∈ Λ'.grp) (hΘ : ∀ c, extQ X.E hN Q c ∈ Θ.grp ↔ c ∈ Θ'.grp)
include hΛ hΘ
namespace GlobalTheory.TilClass
theorem _root_.solution (p : DecoF X.E n ∅ Pr.vGs Q) (a : FrmG Λ Θ) :
    a ∈ MulAction.stabilizer (FrmG Λ Θ) (tilFr (ST := Pr.vT u) hN (Pr.piT u) p) ↔
      ∃ g ∈ MulAction.stabilizer (FrmG Λ' Θ') p,
        FrmG.incl Λ Θ a = (extUH hN g.1, extGH hN g.2.1.1, extQ X.E hN Q g.2.2.1) := by
  constructor
  · intro ha
    obtain ⟨g, e, hg⟩ := exists_ext_level hX hPr u hN hQ (fun h => (hΛ h).1) (fun c => (hΘ c).1) a p p ha
    exact ⟨g, hg, e⟩
  · rintro ⟨g, hg, e⟩
    have h := tilFr_smul (ST := Pr.vT u) hN (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u) hQ (FrmG.incl Λ' Θ' g) p
    rw [show FrmG.incl Λ' Θ' g • p = p from hg] at h
    show FrmG.incl Λ Θ a • tilFr (ST := Pr.vT u) hN (Pr.piT u) p = tilFr (ST := Pr.vT u) hN (Pr.piT u) p
    rw [e]
    exact h.symm
end GlobalTheory.TilClass
