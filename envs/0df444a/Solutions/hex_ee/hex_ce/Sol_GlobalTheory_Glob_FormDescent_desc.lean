-- Prove2me | solution 1 for GlobalTheory.Glob.FormDescent.desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:40:27.462519+00:00
-- url     : https://prove2.me/submissions/155a6c80-93be-4fac-ad9b-d047b7f07501

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_c8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianFormDescentCoefficientField
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0e.hex_e4.Thm_GlobalTheory_LvT_BuiltChain_evV_rho
import Theorems.hex_d5.hex_f5.Thm_GlobalTheory_LvT_BuiltChain_polOf_evV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
noncomputable section
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.FormDescent
namespace GlobalTheory.Glob.FormDescent
theorem _root_.solution : ∀ {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ) {n : ℕ} (S : GStep E K n) (lam : ι → DomWeight n) (h : (S.fam emb lam).Ok) (z : S.Cl → GlobalTheory.Mem.Col2.Fr emb σ n → ℂ), z ∈ S.Fi emb σ lam → ∀ v : S.Cl → Formalism.L2.DIV.VV K lam, (∀ c, z c = evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ (v c)) → ∃ y : S.FormsK emb lam h, (∀ c, y.1 c = v c) ∧ S.embF emb σ lam h y = z := by
  intro E K ι _ _ _ _ _ _ _ emb σ n S lam h z hz v hv
  have hinj : Function.Injective (evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ) := by
    intro a b hab
    have h1 := congrArg (polOf (Gr emb σ n) (shiftOf lam) (fr0 emb σ n)) hab
    rw [GlobalTheory.LvT.BuiltChain.polOf_evV, GlobalTheory.LvT.BuiltChain.polOf_evV] at h1
    exact Subtype.ext (MvPolynomial.map_injective σ σ.injective h1)
  refine ⟨⟨v, fun c g => ?_⟩, fun c => rfl, ?_⟩
  · apply hinj
    show evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ (S.rho emb lam c.1 g.1 (v c)) = _
    rw [GlobalTheory.LvT.BuiltChain.evV_rho, ← hv c]
    exact (hz c).2 ⟨g.1, g.2⟩
  · funext c
    exact (hv c).symm
end GlobalTheory.Glob.FormDescent
