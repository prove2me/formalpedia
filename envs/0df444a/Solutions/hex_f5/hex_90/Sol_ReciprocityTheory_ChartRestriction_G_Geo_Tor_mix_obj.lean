-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.mix_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:40.212937+00:00
-- url     : https://prove2.me/submissions/0204144c-b276-4024-966c-f316bb0d70fb

import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Theorems.hex_a0.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mix_core
import Theorems.hex_0e.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_theta_pt_pow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a2.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_SAB_rosatiAdj
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
set_option maxHeartbeats 800000
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) {D : Datum H} {l : Level H} {B : Type} [CommRing B] {b₀ : Base l B} {s₀ : S ⟶ Sp B}
    (o : Obj D l b₀ s₀) {R : Type} [CommRing R] {x₀ : Sp R ⟶ S} {π : 𝓞 E} {g n : ℕ} (hπ : π * H.bar π = g) (hM : l.M = g * n)
    (hle : l.Mb ≤ Ideal.span {H.bar π}) {s : LB.Sec (LPow o.t.G o.t.PP.L 1 (Over.mk x₀))} {t t₁ b : Over.mk x₀ ⟶ o.t.G}
    {F : LB.Sec (LPow o.t.G o.t.PP.L ((l.M : ℤ) ^ 2) (Over.mk x₀))}
    {hh : LB.Sec (LPow o.t.G o.t.PP.L ((g * n ^ 2 : ℕ) : ℤ) (Over.mk x₀))}
    (hb : ∀ a ∈ Ideal.span {H.bar π}, b ≫ o.t.act.act a = 1) (ht : t = (b ≫ o.t.act.act π) ^ n * t₁)
    (hF : VtOver o.t.PP l.M (fun x => ∀ a ∈ l.Mb ^ 2, x ≫ o.t.act.act a = 1) s t F)
    (hH : MixedOver o.t.PP (o.t.act.act π) n (g * n ^ 2) (fun x => ∀ a ∈ l.Mb ^ 2, x ≫ o.t.act.act a = 1) s t₁ b hh) :
    EndPull o.t.PP (o.t.act.act (H.bar π)) ((l.M : ℤ) ^ 2) ((g * n ^ 2 : ℕ) : ℤ) hh F := by
  haveI := o.t.comm
  have hbb : ∀ a : 𝓞 E, H.bar (H.bar a) = a := fun a => by
    apply RingOfIntegers.ext
    show ((H.bar (H.bar a) : 𝓞 E) : E) = (a : E)
    rw [H.bar_eq, H.bar_eq, IsCMField.complexConj_apply_apply]
  have h0 : o.t.act.act 0 = 1 := by simpa using o.t.act.add 0 0
  have hnat : ∀ k : ℕ, o.t.act.act (k : 𝓞 E) = mulA o.t.G k := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero, h0, mulA, pow_zero]
    | succ k ih =>
      simp only [mulA] at ih ⊢
      rw [Nat.cast_succ, o.t.act.add, ih, o.t.act.one, pow_succ]
  have hA : IsAbelianScheme o.t.G := by
    have hp := o.proper
    obtain ⟨⟩ := o.t.semi
    constructor <;> assumption
  have htop : l.Mb ^ 2 ⊔ (l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) ^ 2 = ⊤ :=
    Ideal.pow_sup_pow_eq_top l.coprime
  have h1mem : (1 : 𝓞 E) ∈ l.Mb ^ 2 ⊔ (l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) ^ 2 := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨e, he, w, hw, hew⟩ := Submodule.mem_sup.mp h1mem
  have hw' : w ∈ (l.Mb ^ 2).map (H.bar : 𝓞 E →+* 𝓞 E) := by rw [Ideal.map_pow]; exact hw
  obtain ⟨y, hy, hyw⟩ := (Ideal.mem_map_iff_of_surjective _ H.bar.surjective).mp hw'
  have hbw : H.bar w ∈ l.Mb ^ 2 := by
    rw [← hyw]
    show H.bar (H.bar y) ∈ _
    rw [hbb]; exact hy
  have hMb : (l.M : 𝓞 E) ∈ l.Mb := by
    have hm : (l.M : 𝓞 E) ∈ l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
      rw [l.prod]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.mul_le_inf.trans inf_le_left) hm
  haveI := o.t.act.hom π
  haveI := o.t.act.hom (H.bar π)
  haveI := o.t.act.hom e
  haveI := o.t.act.hom (H.bar e)
  refine mix_core o.t.cub hG hA o.t.sym hM l.odd (o.t.act.act π) (o.t.act.act (H.bar π))
    (o.t.act.act e) (o.t.act.act (H.bar e)) ?_ ?_ ?_ ?_ (o.t.rosatiAdj e)
    (fun x => ∀ a ∈ l.Mb ^ 2, x ≫ o.t.act.act a = 1) ?_ ?_ ?_ ?_ ?_ ?_ ht hF hH
  · rw [← o.t.act.mul, mul_comm, hπ, hnat]
  · rw [← o.t.act.mul, hπ, hnat]
  · rw [← o.t.act.mul, ← o.t.act.mul, mul_comm]
  · rw [← o.t.act.mul, ← o.t.act.mul, mul_comm]
  · exact fun x hx => hx e he
  · intro x hx
    have h1 : o.t.act.act (H.bar e) * o.t.act.act (H.bar w) = 𝟙 _ := by
      rw [← o.t.act.add, ← map_add, hew, map_one, o.t.act.one]
    have h2 := congrArg (fun u => x ≫ u) h1
    simp only [comp_mul, hx _ hbw, _root_.mul_one, Category.comp_id] at h2
    exact h2
  · intro x hx
    have h3 := hx ((l.M ^ 2 : ℕ) : 𝓞 E) (by rw [Nat.cast_pow]; exact Ideal.pow_mem_pow hMb 2)
    rwa [hnat, mulA, comp_pow, Category.comp_id] at h3
  · exact fun W => theta_pt_pow o.t.cub o.ktriv x₀ (k := n ^ 2) (by simp) W
  · exact fun a ha => hb a (hle (Ideal.pow_le_self two_ne_zero ha))
  · exact hb _ (Ideal.mem_span_singleton_self _)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
