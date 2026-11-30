-- Prove2me | solution 1 for Formalism.L2.psiAct_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:38.034369+00:00
-- url     : https://prove2.me/submissions/46697ca1-1af6-4c70-b621-5c358079d313

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Theorems.hex_5a.hex_98.Thm_Formalism_L2_NCov_part_le_comap
import Theorems.hex_cc.hex_8b.Thm_Formalism_L2_NCov_off_le_comap
import Theorems.hex_5a.hex_4e.Thm_Formalism_L2_hecke_transport
import Theorems.hex_d6.hex_1f.Thm_Formalism_L2_NCov_disjoint_part_off
import Theorems.hex_20.hex_ae.Thm_Formalism_L2_castMt_castMtInv
import Theorems.hex_b3.hex_56.Thm_Formalism_L2_finrank_V
import Theorems.hex_1e.hex_1e.Thm_Formalism_L2_genAt_iff
import Theorems.hex_ce.hex_88.Thm_Formalism_L2_gens_hypsTw
import Theorems.hex_3e.hex_9d.Thm_Formalism_L2_locPl_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) (HT : HeckeTied D M) (hex : SplitEx D) :
    PsiAct T := by
  intro j w i h v k hvk
  obtain ⟨e1, e2⟩ := (D.nd.locs_mem j w i).1 h
  have h1 : 1 ≤ j := e1 ▸ (D.nd.j_range i).1
  have h2 : j ≤ D.R.m := e1 ▸ (D.nd.j_range i).2
  obtain ⟨hfd, -⟩ := finrank_V T.B j w
  haveI := hfd
  obtain ⟨hS, -, -⟩ := gens_hypsTw T.B hstd h1 h2 (locPl_of_mem D h)
  have hinj := IsFractionRing.injective (T.B.Oc j w) (FractionRing (T.B.Oc j w))
  have hdisj := NCov.disjoint_part_off hinj hS (T.mx j w i)
  have hmem : T.B.hK j w v k ∈ heckeAlg T.B j w := Algebra.subset_adjoin ⟨v, k, hvk, rfl⟩
  obtain ⟨hso, hk1, hk2⟩ := (genAt_iff T h v k).2 hvk
  obtain ⟨s, ϖ, hconj, hunif⟩ := hex v hso.1
  set A := (D.nd.act i (D.nd.hT i v k)).baseChange (FractionRing (D.nd.O i))
  let F1 := (T.Psi j w i h).comp A
  let F2 := (T.B.hK j w v k).comp (T.Psi j w i h)
  suffices hall : LinearMap.eqLocus F1 F2 = ⊤ by
    intro z
    have hz : z ∈ LinearMap.eqLocus F1 F2 := by rw [hall]; exact Submodule.mem_top
    exact LinearMap.mem_eqLocus.1 hz
  rw [eq_top_iff, ← D.nd.prMt_span i, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  show T.Psi j w i h (A (D.nd.prMt i x)) = T.B.hK j w v k (T.Psi j w i h (D.nd.prMt i x))
  set x' := castMtInv D h (T.B.hL j w v k (castMt D h x))
  have hμ : D.nd.mu i = D.what₂.muTw w := by rw [D.nd.mu_w i, e2]
  have hdef := T.B.hL_def j w h1 h2 v k s ϖ hvk hconj hunif (castMt D h x)
  have hx' : castMt D h x' = T.B.hL j w v k (castMt D h x) := castMt_castMtInv D h _
  rw [← hx'] at hdef
  have hrec := (hecke_transport (M := M) hμ e1 (D.nd.j_range i).1 (D.nd.j_range i).2 h1 h2 (mtL_eq D h) s ϖ k
    x x').1 hdef
  have hA : D.nd.prMt i x' = A (D.nd.prMt i x) :=
    HT.hT i v k s ϖ hso hconj hunif hk1 hk2 x x' hrec
  rw [← hA]

  have hp1 : T.Psi j w i h (D.nd.prMt i x') ∈ NCov.part (heckeAlg T.B j w) (T.mx j w i) :=
    (T.Psi_range j w i h _).2 ⟨_, rfl⟩
  have hp2 : T.B.hK j w v k (T.Psi j w i h (D.nd.prMt i x)) ∈ NCov.part (heckeAlg T.B j w) (T.mx j w i) :=
    NCov.part_le_comap hS hmem _ ((T.Psi_range j w i h _).2 ⟨_, rfl⟩)
  have ho1 := T.Psi_pr j w i h x'
  have ho2 : T.B.hK j w v k (T.Psi j w i h (D.nd.prMt i x) - T.B.iV j w (castMt D h x)) ∈
      NCov.off (heckeAlg T.B j w) (T.mx j w i) :=
    NCov.off_le_comap hS hmem _ (T.Psi_pr j w i h x)
  rw [hx', ← T.B.hK_def] at ho1
  rw [map_sub] at ho2
  have hd : T.Psi j w i h (D.nd.prMt i x') - T.B.hK j w v k (T.Psi j w i h (D.nd.prMt i x)) ∈
      NCov.off (heckeAlg T.B j w) (T.mx j w i) := by
    have := Submodule.sub_mem _ ho1 ho2
    rwa [sub_sub_sub_cancel_right] at this
  have hz := Submodule.disjoint_def.1 hdisj _ (Submodule.sub_mem _ hp1 hp2) hd
  exact sub_eq_zero.1 hz
end Formalism.L2
