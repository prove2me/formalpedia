-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PRankGe.coverOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:29.111376+00:00
-- url     : https://prove2.me/submissions/4ec8d78e-c156-49b4-a633-a9df387aa166

import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_a9.hex_6a.Thm_Formalism_MainNotions_G_KAat_IsCG_chart
import Theorems.hex_89.hex_1c.Thm_Formalism_MainNotions_G_KAat_IsCG_orbit
import Theorems.hex_08.hex_5d.Thm_Formalism_MainNotions_G_KAat_exists_isCG
import Theorems.hex_12.hex_44.Thm_Formalism_MainNotions_G_KAat_exists_of_cls
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PRankGe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Module Formalism.MainNotions.G.CmpJ.PCard
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
open Classical
namespace Formalism.MainNotions.G.CmpJ.PRankGe
theorem _root_.solution {S : StepIn M i hi G} {e : D.what₂.LL →+* G.Kf} (H : ∀ β, S.Core e β) (X : KAat.ChX S) (β : S.Ch) :
    ∃ rep, RepOk S β rep ∧ Cover (Hc S β) rep := by
  have hex : ∀ c : {c // S.chOf c = β}, ∃ (a0 : S.cmpt β) (L : G.P.Tup) (γ₀ : GL (Fin (D.R.N i)) D.host.E),
      G.P.IsLatTup L ∧ KAat.IsCG S (S.eC ⟨β, a0⟩) L c.1 γ₀ := by
    rintro ⟨c0, hc0⟩
    subst hc0
    obtain ⟨a, L, γ₀, hL, hcg⟩ := KAat.exists_of_cls H c0
    obtain ⟨β', a0, hc, g, κ₀, ha, hrest⟩ := id hcg
    subst hc
    exact ⟨a0, L, γ₀, hL, ha ▸ hcg⟩
  choose a0 L γ₀ hL hcg using hex
  refine ⟨fun c => (a0 c, L c), fun c => ?_, fun a L' hL' => ?_⟩
  · obtain ⟨β', a0', hc, g, κ₀, ha, hLg, hγ, hpt⟩ := hcg c
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (S.eC.injective ha)
    cases eq_of_heq h
    exact ⟨g, γ₀ c, κ₀, hγ, hLg, hpt⟩
  · obtain ⟨c1, γ1, h1⟩ := KAat.exists_isCG H (S.eC ⟨β, a⟩) L' hL'
    have hc1 : S.chOf c1 = β := by rw [KAat.IsCG.chart h1, Equiv.symm_apply_apply]
    obtain ⟨ha, γ, hγ⟩ := KAat.IsCG.orbit H X (hcg ⟨c1, hc1⟩) h1
    obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 (S.eC.injective ha)
    exact ⟨⟨c1, hc1⟩, γ, eq_of_heq h, hγ⟩
end Formalism.MainNotions.G.CmpJ.PRankGe
