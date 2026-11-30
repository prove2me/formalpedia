-- Prove2me | solution 1 for UpperTheory.V.Pa.raw_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:28.515618+00:00
-- url     : https://prove2.me/submissions/f3f9aec1-7df8-482e-b1de-7b26aa0f25c4

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_aa.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_TwquotEx
import Definitions.hex_16.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_ResidDesc
import Definitions.hex_b1.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PairDesc
import Definitions.hex_e0.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AutDesc
import Definitions.hex_19.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PtDesc
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_NonssDesc
import Definitions.hex_ea.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_ComapLam
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Definitions.hex_2a.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_RawMain
import Theorems.hex_71.hex_e7.Thm_UpperTheory_V_Pa_TWQuot_proL
import Theorems.hex_e9.hex_ec.Thm_UpperTheory_V_Pa_aut_desc
import Theorems.hex_11.hex_98.Thm_UpperTheory_V_Pa_comap_lam
import Theorems.hex_79.hex_2b.Thm_UpperTheory_V_Pa_nonss_desc
import Theorems.hex_27.hex_75.Thm_UpperTheory_V_Pa_pair_desc
import Theorems.hex_cc.hex_35.Thm_UpperTheory_V_Pa_pl_props
import Theorems.hex_d2.hex_94.Thm_UpperTheory_V_Pa_pt_desc
import Theorems.hex_80.hex_42.Thm_UpperTheory_V_Pa_resid_desc
import Theorems.hex_6b.hex_bc.Thm_UpperTheory_V_Pa_twquot_ex
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    CoreBC → Raw := by
  intro core l _ L G0 T n O _ _ _ _ _ r B _ _ _ u J D A hl hA hgen h x hcard
  obtain ⟨Q⟩ := twquot_ex l L G0 T
  have hopen : IsOpen (T.H.toSubgroup : Set G0.Γ) := T.H.toOpenSubgroup.isOpen
  have hle : T.H.toSubgroup ≤ G0.η.ker := fun a ha => T.H_η a ha
  have hPL : PL l T.H.toSubgroup ≤ T.H.toSubgroup := (pl_props l G0.Γ T.H.toSubgroup hopen).2.2.1
  obtain ⟨r', hc, hIp⟩ := resid_desc l L G0 Q.G0' Q.g0 n O r (fun a ha i => hA.1 a (hPL (by
    rw [← Q.ker0, MonoidHom.mem_ker, ← Glob.Hom.coe_p₀, ha]; rfl)) i)
  obtain ⟨u', hD, hψ⟩ := pair_desc l L G0 Q.G0' Q.g0 n O r r' B u T.H.toSubgroup hopen hle hA.1 Q.ker0 hc
  obtain ⟨A'⟩ := aut_desc l L G0 T Q n O r r' B u u' J Empty D hA hc hD hψ A
  choose x' hker hK using fun i => pt_desc l L G0 T Q n O r r' B u u' (D + n * T.q) (x i) hA hc hD hψ
  have hns := nonss_desc l L G0 Q.G0' Q.g0 n O r r' B u u' T.H.toSubgroup hopen hle hA.1 Q.ker0 hc hD hψ
  have hA' : Adapted Q.grp (r := r') := by
    refine ⟨fun g hg i => ?_, hIp hA.2⟩
    obtain ⟨a, rfl⟩ := Q.g0.p₀_surj g
    have := hA.1 a ((Q.H'_iff a).1 hg) i
    rw [hc.1 i] at this
    exact this
  have hsub : pairVals u ⊆ pairVals u' := by
    rintro b (⟨i, g, rfl⟩ | ⟨v, i, g, rfl⟩)
    · refine Or.inl ⟨i, Q.g0.p₀ g, ?_⟩
      rw [← hD, (comap_lam n B _ _ Q.g0.p₀ u'.D).2.1]
      congr 1
      exact MonoidAlgebra.mapDomain_single
    · exact Or.inr ⟨v, i, g, by rw [hψ]⟩
  have hgen' : GenBy O (pairVals u') := fun N b =>
    (hgen N b).imp fun a ha => ⟨Algebra.adjoin_mono hsub ha.1, ha.2⟩
  have main := core l L Q.G0' Q.grp n O r' B u' J D A' hl Q.proL hA' hgen' h x'
    (fun i => by rw [hK i, hK 0]; exact hcard i)
  have hfun : (fun i => RingHom.ker (x' i).f) = fun i => RingHom.ker (x i).f := funext hker
  rw [hfun] at main
  intro e he hq q hqp hqle hst
  refine main e (fun i => ⟨(he i).1, (hns _).1 (he i).2.1, (he i).2.2⟩) ?_ q hqp hqle ?_
  · obtain ⟨q₁, h1, h2, h3⟩ := hq
    exact ⟨q₁, h1, (hns _).2.1 h2, h3⟩
  · exact hst.imp (hns q).2.1 (hns q).1
end UpperTheory.V.Pa
