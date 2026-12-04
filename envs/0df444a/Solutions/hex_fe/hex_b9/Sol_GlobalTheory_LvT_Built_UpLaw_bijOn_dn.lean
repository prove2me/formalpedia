-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UpLaw.bijOn_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:22:01.171514+00:00
-- url     : https://prove2.me/submissions/6b8c368e-55e0-438b-b810-760261721ffe

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeNotMemOfMemQE
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Definitions.hex_11.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SameOfAbove
import Theorems.hex_0f.hex_cb.Thm_GlobalTheory_LvT_Built_UpLaw_above_iff
import Theorems.hex_15.hex_34.Thm_Formalism_L2_Col_Deco_IsUp_sameAt
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_73.hex_9f.Thm_GlobalTheory_Mem_Col2_PtY_mv_spec
import Theorems.hex_0f.hex_12.Thm_P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UpLaw
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n} {β : Type} [Fintype β] [DecidableEq β]
  {Λ : β → LevFam X.E X.K n SG} {Θ : β → LevQFam X.E X.K n Q} {pref : DecoF X.E n ST SG Q → Prop} {T : ℕ} {P : ST}
  (hP : MoveHyp ST SG P) (hT : (T : 𝓞 X.E) ∈ P.1.asIdeal ∧ (T : 𝓞 X.E) ∉ P.1.asIdeal ^ 2)
  (hQ : ∀ w : Q, w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1) (hy : y.Off P.1)
include hP hT hQ hy
namespace GlobalTheory.LvT.Built.UpLaw
theorem _root_.solution (b : β) (p : PtY ST SG Q y) : Set.BijOn (fun q : PtY ST SG Q y => q.1.1.deco)
    {q | Above (tdatY ST T y β Λ Θ pref) b P q p} {d | d.1.IsUp P (T : 𝓞 X.E) p.1.1.deco.1} := by
  refine ⟨fun q hq => ((above_iff hP hT hQ hy b q p).1 hq).1, fun q hq q' hq' e => ?_, fun d hd => ?_⟩
  · have h := ((above_iff hP hT hQ hy b q p).1 hq).2
    have h' := ((above_iff hP hT hQ hy b q' p).1 hq').2
    exact PtY.ext' e (h.1.symm.trans h'.1) (h.2.symm.trans h'.2)
  · have hs := fun w h1 h2 => (Deco.IsUp.sameAt d.2 hP hd (Q := w) h1 h2).localization_eq.symm
    have h := p.mv_spec d (fun w => hs w.1 (hQ w).1 (hQ w).2) (hy _ _ hs)
    refine ⟨p.mv d, (above_iff hP hT hQ hy b _ p).2 ⟨?_, h.2.1.symm, h.2.2.symm⟩, h.1⟩
    rw [h.1]
    exact hd
end GlobalTheory.LvT.Built.UpLaw
