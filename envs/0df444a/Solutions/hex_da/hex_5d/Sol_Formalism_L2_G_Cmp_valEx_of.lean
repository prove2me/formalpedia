-- Prove2me | solution 1 for Formalism.L2.G.Cmp.valEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:50:11.438263+00:00
-- url     : https://prove2.me/submissions/7186b186-dd56-46cf-809b-491578b96a6b

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Theorems.hex_18.hex_cb.Thm_Formalism_L2_G_Cmp_isTr_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_40.hex_be.Thm_Formalism_L2_G_Cmp_frames_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
variable (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ)
  (G : GAtP p) (A : LocAt F E n G) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
  {V cls : Type} [AddCommGroup V] [Module LL V] (embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ))
  (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
variable {S emb embLL G A pos embV yc}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (hU : RatInU (F := F) (σ := σ) (J := J))
    (hA : AdExt S emb embLL embV yc) (hP : PtEx S G A yc) (hO : PtOne S G A) (hR : EvRatPt S emb embLL G A pos embV) :
    ValEx S emb embLL G A pos embV yc := by
  intro x i L hL
  choose g0 hg0 hLg using hL
  let g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v) := fun v => ((Matrix.isUnit_iff_isUnit_det _).2 (hg0 v)).unit
  have hg : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) := hLg
  obtain ⟨c, γ, κ, hγ, hpt⟩ := hP i g
  obtain ⟨Q, hQV, hQ⟩ := hR x c γ hγ κ
  obtain ⟨fa, hfa, hfac⟩ := hA x
  let x0 := ptU (S := S) hU γ hγ (yc c) κ
  have key : ∀ z, evC G.P A.rk pos (gramC J emb) (crdB emb A.B) (MvPolynomial.map embLL Q) z = fa x0 z := by
    intro z
    obtain ⟨z', hz'⟩ := frames_tr emb hc γ hγ z
    rw [hQ z z' hz', hfa γ hγ (yc c) x0 κ rfl z z' hz', hfac c]
  refine ⟨Q, hQV, fun g' hg' c' γ' hγ' κ' hpt' z z' hz' => ?_⟩
  let x1 := ptU (S := S) hU γ' hγ' (yc c') κ'
  obtain ⟨κ0, h01, hχ⟩ := hO i L g g' x0 x1 hg hg' hpt hpt'
  have e1 : fa x1 z = (S.chi κ0 : ℂ) * fa x0 z :=
    hfa 1 (Subgroup.one_mem _) x0 x1 κ0 (by rw [map_one, one_mul]; exact h01) z z (isTr_one z)
  have e2 : fa x1 z = (S.chi κ' : ℂ) * fa (yc c') z' := hfa γ' hγ' (yc c') x1 κ' rfl z z' hz'
  rw [key, ← hfac c', ← e2, e1, hχ, one_mul]
end Formalism.L2.G.Cmp
