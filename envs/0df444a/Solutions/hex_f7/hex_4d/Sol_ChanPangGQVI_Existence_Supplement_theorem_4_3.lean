-- Prove2me | solution 1 for ChanPangGQVI.Existence.Supplement.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:38:38.318342+00:00
-- url     : https://prove2.me/submissions/ac560c09-28f3-4d09-a034-97a1837186e4

import Mathlib
import Definitions.hex_84.hex_06.Def_ChanPangGQVI_Existence_GQVI
import Definitions.hex_77.hex_d9.Def_ChanPangGQVI_Existence_GICP
import Definitions.hex_29.hex_7e.Def_ChanPangGQVI_Existence_IsContractibleSet
import Definitions.hex_2d.hex_bd.Def_ChanPangGQVI_Existence_Supplement_PseudoMonotone

open scoped RealInnerProductSpace

open ChanPangGQVI
open ChanPangGQVI.Existence
open ChanPangGQVI.Existence.Supplement

open ChanPangGQVI.Existence
set_option maxHeartbeats 0

/-- Chan and Pang 1982, p. 219, Theorem 4.3. Let `f`, `K` be point-to-set mappings of `ℝⁿ`.
Suppose there exist `x⁰ ∈ ⋂_{all x} K(x)` and `y⁰ ∈ f(x⁰) ∩ [(⋃_{x ∈ ℝⁿ} K(x))*]⁰`, that `f` is
pseudo-monotone with respect to `K`, and that conditions (i) and (ii) of Corollary 4.1 hold:
(i) `f` is a nonempty contractible compact valued upper semicontinuous mapping on `ℝⁿ` and `K` is
convex valued; (ii) there is `ρ₀ > 0` such that `K(x) ∩ B_ρ` is a continuous mapping for all
`ρ ≥ ρ₀`. Then `GQVI(K, f)` has a solution.

`[S*]⁰` is the interior of the dual set `S* = {y | yᵀ z ≥ 0 ∀ z ∈ S}` (`dualConeSet`). Conditions
(i)–(ii) are written as in the published `corollary_4_1`, with `f` for `μ`; "continuous mapping"
is upper and lower hemicontinuity on `ℝⁿ`. Implicit hypothesis made explicit: `K(x) ∩ B_ρ` is
closed for every `x` and `ρ ≥ ρ₀` (`hKB_closed`, Berge's compact values). Condition (4) of
Corollary 4.1 is not assumed. -/
theorem solution {n : ℕ} (f K : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x0 y0 : EuclideanSpace ℝ (Fin n)) (hx0 : ∀ x, x0 ∈ K x)
    (hy0f : y0 ∈ f x0) (hy0 : y0 ∈ interior (dualConeSet (⋃ x, K x)))
    (hpm : IsPseudoMonotoneWRT f K)
    (hf_ne : ∀ x, (f x).Nonempty) (hf_contr : ∀ x, IsContractibleSet (f x))
    (hf_cpt : ∀ x, IsCompact (f x)) (hf_usc : UpperHemicontinuous f)
    (hK_conv : ∀ x, Convex ℝ (K x))
    (ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hKB_usc : ∀ ρ ≥ ρ0,
      UpperHemicontinuous (fun x => K x ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ))
    (hKB_lsc : ∀ ρ ≥ ρ0,
      LowerHemicontinuous (fun x => K x ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ))
    (hKB_closed : ∀ ρ ≥ ρ0, ∀ x,
      IsClosed (K x ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)) :
    ∃ x y : EuclideanSpace ℝ (Fin n), IsGQVISolution K f x y := by
        exact (by
          classical
          let E := EuclideanSpace ℝ (Fin n)
          let W := E × E
          have hcone : ∃ δ : ℝ, 0 < δ ∧ ∀ x z, z ∈ K x → δ * ‖z‖ ≤ ⟪y0, z⟫ := by
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy0)
            refine ⟨ε / 2, half_pos hε, ?_⟩
            intro x z hz
            by_cases hzero : z = 0
            · simp [hzero]
            have hn : 0 < ‖z‖ := norm_pos_iff.mpr hzero
            have hp : y0 - (ε / (2 * ‖z‖)) • z ∈ dualConeSet (⋃ x, K x) := by
              apply interior_subset
              apply hball
              rw [Metric.mem_ball, dist_eq_norm]
              simp only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
              rw [abs_of_pos (div_pos hε (mul_pos (by norm_num) hn))]
              field_simp
              linarith
            have hi := hp z (Set.mem_iUnion.mpr ⟨x, hz⟩)
            rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
            have heq : ε / (2 * ‖z‖) * ‖z‖ ^ 2 = ε / 2 * ‖z‖ := by
              field_simp
              <;> ring
            rw [heq] at hi
            linarith
          obtain ⟨δ, hδ, hδcone⟩ := hcone
          have hout : ∃ R : ℝ, ρ0 ≤ R ∧ ‖x0‖ < R ∧ ⟪y0, x0⟫ / δ < R ∧
              ∀ x, x ∈ K x → R ≤ ‖x‖ → ∀ y ∈ f x, 0 ≤ ⟪x - x0, y⟫ := by
            refine ⟨max ρ0 (max ‖x0‖ (⟪y0, x0⟫ / δ)) + 1, ?_, ?_, ?_, ?_⟩
            · linarith [le_max_left ρ0 (max ‖x0‖ (⟪y0, x0⟫ / δ))]
            · linarith [le_max_right ρ0 (max ‖x0‖ (⟪y0, x0⟫ / δ)),
                le_max_left ‖x0‖ (⟪y0, x0⟫ / δ)]
            · linarith [le_max_right ρ0 (max ‖x0‖ (⟪y0, x0⟫ / δ)),
                le_max_right ‖x0‖ (⟪y0, x0⟫ / δ)]
            · intro x hx hnorm y hy
              apply hpm x0 x (hx0 x0) hx y0 hy0f y hy
              rw [real_inner_comm, inner_sub_right]
              have hbound := hδcone x x hx
              have hR : ⟪y0, x0⟫ / δ ≤ ‖x‖ := by
                have := le_max_right ρ0 (max ‖x0‖ (⟪y0, x0⟫ / δ))
                have := le_max_right ‖x0‖ (⟪y0, x0⟫ / δ)
                linarith
              have hm := (div_le_iff₀ hδ).mp hR
              nlinarith
          obtain ⟨R, hRρ, hxR, hRbound, hout⟩ := hout
          have hext : ∀ (r : ℝ) (x a y : E),
              ‖a‖ < r → a ∈ K x →
              (∀ z ∈ K x ∩ Metric.closedBall 0 r, 0 ≤ ⟪z - a, y⟫) →
              ∀ z ∈ K x, 0 ≤ ⟪z - a, y⟫ := by
            intro r x a y har ha htr
            have hlocal : IsLocalMinOn (fun z => ⟪y, z⟫) (K x) a := by
              have hb : Metric.closedBall (0 : E) r ∈ nhds a := by
                apply Metric.closedBall_mem_nhds_of_mem
                simpa [Metric.mem_ball, dist_zero_right] using har
              filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hb] with z hz hzb
              have hi := htr z ⟨hz, hzb⟩
              rw [inner_sub_left, real_inner_comm y z, real_inner_comm y a] at hi
              exact sub_nonneg.mp hi
            have hm := IsMinOn.of_isLocalMinOn_of_convexOn ha hlocal
              ((innerₗ (E) y).convexOn (hK_conv x))
            intro z hz
            have hi := hm hz
            rw [inner_sub_left, real_inner_comm y z, real_inner_comm y a]
            exact sub_nonneg.mpr hi
          let C : Set (E) := Metric.closedBall 0 R
          let V : E → Set (E) := fun x => K x ∩ C
          have hC : IsCompact C := isCompact_closedBall _ _
          have hx0C : x0 ∈ C := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hxR.le
          have hVne (x : E) : (V x).Nonempty := ⟨x0, hx0 x, hx0C⟩
          have hVcpt (x : E) : IsCompact (V x) :=
            hC.of_isClosed_subset (hKB_closed R hRρ x) Set.inter_subset_right
          have hVconv (x : E) : Convex ℝ (V x) :=
            (hK_conv x).inter (convex_closedBall _ _)
          have hboundf : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ C, ∀ y ∈ f x, ‖y‖ < M := by
            apply hC.induction_on (p := fun S => ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, ∀ y ∈ f x, ‖y‖ < M)
            · exact ⟨1, zero_lt_one, by simp⟩
            · intro S T hST ⟨M, hM, hMT⟩
              exact ⟨M, hM, fun x hx => hMT x (hST hx)⟩
            · intro S T ⟨M, hM, hMS⟩ ⟨N, hN, hNT⟩
              refine ⟨max M N, lt_of_lt_of_le hM (le_max_left _ _), ?_⟩
              intro x hx y hy
              rcases hx with hx | hx
              · exact (hMS x hx y hy).trans_le (le_max_left _ _)
              · exact (hNT x hx y hy).trans_le (le_max_right _ _)
            · intro x hx
              obtain ⟨M, hM, hMf⟩ := (hf_cpt x).isBounded.exists_pos_norm_lt
              let U : Set (E) := {x' | f x' ⊆ Metric.ball 0 M}
              have hU : U ∈ nhds x := hf_usc.forall_isOpen x _ Metric.isOpen_ball (by
                intro y hy
                simpa [Metric.mem_ball, dist_zero_right] using hMf y hy)
              refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, M, hM, ?_⟩
              intro x' hx' y hy
              simpa [Metric.mem_ball, dist_zero_right] using hx' hy
          obtain ⟨M, hM, hMf⟩ := hboundf
          let B : (W) →
              Set (E) := fun p =>
                {z | z ∈ V p.1 ∧ ∀ w ∈ V p.1, ⟪p.2, z⟫ ≤ ⟪p.2, w⟫}
          have hBne (p : W) : (B p).Nonempty := by
            obtain ⟨z, hz, hmin⟩ := (hVcpt p.1).exists_isMinOn (f := fun z => ⟪p.2, z⟫) (hVne p.1)
              ((continuous_const.inner continuous_id).continuousOn)
            exact ⟨z, hz, hmin⟩
          have hBconv (p : W) : Convex ℝ (B p) := by
            intro z hz w hw a b ha hb hab
            refine ⟨hVconv p.1 hz.1 hw.1 ha hb hab, ?_⟩
            intro q hq
            have hzq := hz.2 q hq
            have hwq := hw.2 q hq
            simp only [inner_add_right, inner_smul_right]
            calc
              _ ≤ a * ⟪p.2, q⟫ + b * ⟪p.2, q⟫ :=
                add_le_add (mul_le_mul_of_nonneg_left hzq ha) (mul_le_mul_of_nonneg_left hwq hb)
              _ = _ := by rw [← add_mul, hab, one_mul]
          have hBclosed (p : W) : IsClosed (B p) := by
            have heq : B p = V p.1 ∩ ⋂ w ∈ V p.1,
                {z | ⟪p.2, z⟫ ≤ ⟪p.2, w⟫} := by
              ext z
              simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
            rw [heq]
            apply (hKB_closed R hRρ p.1).inter
            exact isClosed_iInter fun w => isClosed_iInter fun _ =>
              isClosed_le (continuous_const.inner continuous_id) continuous_const
          have hBcpt (p : W) : IsCompact (B p) :=
            hC.of_isClosed_subset (hBclosed p) (fun z hz => hz.1.2)
          have hBgraph : ∀ (p : ℕ → W)
              (p0 : W),
              Filter.Tendsto p Filter.atTop (nhds p0) →
              ∀ (z : ℕ → E), (∀ m, z m ∈ B (p m)) →
              ∀ z0, Filter.Tendsto z Filter.atTop (nhds z0) → z0 ∈ B p0 := by
            intro p p0 hp z hz z0 hzz
            have hp1 := (continuous_fst.tendsto p0).comp hp
            have hp2 := (continuous_snd.tendsto p0).comp hp
            have hzV : z0 ∈ V p0.1 := by
              apply ((upperHemicontinuous_iff.mp (hKB_usc R hRρ)) p0.1).mem_of_tendsto
                (hKB_closed R hRρ p0.1) hp1 _ hzz
              exact (Filter.Eventually.of_forall (fun m => (hz m).1)).frequently
            refine ⟨hzV, ?_⟩
            intro w hw
            obtain ⟨v, hv, hvlim⟩ :=
              ((lowerHemicontinuous_iff.mp (hKB_lsc R hRρ)) p0.1).exists_seq_tendsto hp1 hw
            apply le_of_tendsto_of_tendsto (hp2.inner hzz)
              (hp2.inner hvlim)
            filter_upwards [hv] with m hm
            exact (hz m).2 (v m) hm
          have hfcontract (x : E) : ContractibleSpace (f x) := by
            obtain ⟨a, ha, g, hgc, hgm, hg⟩ := hf_contr x
            apply (contractible_iff_id_nullhomotopic (f x)).mpr
            refine ⟨⟨a, ha⟩, ⟨⟨⟨fun p => ⟨g ((p.2 : E), (p.1 : ℝ)),
              hgm ⟨p.2.property, p.1.property⟩⟩, ?_⟩, ?_, ?_⟩⟩⟩
            · apply Continuous.subtype_mk
              apply hgc.comp_continuous
              · fun_prop
              · intro p
                exact ⟨p.2.property, p.1.property⟩
            · intro z
              apply Subtype.ext
              exact (hg z z.property).1
            · intro z
              apply Subtype.ext
              exact (hg z z.property).2
          let T : (W) →
              Set (W) :=
            fun p => (B p) ×ˢ (f p.1)
          let D : Set (W) :=
            C ×ˢ Metric.closedBall 0 M
          have hDne : D.Nonempty := ⟨(x0, 0), hx0C, Metric.mem_closedBall_self hM.le⟩
          have hDcpt : IsCompact D := hC.prod (isCompact_closedBall _ _)
          have hTne (p : W) : (T p).Nonempty :=
            (hBne p).prod (hf_ne p.1)
          have hTcpt (p : W) : IsCompact (T p) :=
            (hBcpt p).prod (hf_cpt p.1)
          have hTself : ∀ p ∈ D, T p ⊆ D := by
            intro p hp q hq
            refine ⟨hq.1.1.2, ?_⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using (hMf p.1 hp.1 q.2 hq.2).le
          have hTcontr (p : W) :
              ContractibleSpace (T p) := by
            let : ContractibleSpace (B p) := (hBconv p).contractibleSpace (hBne p)
            let : ContractibleSpace (f p.1) := hfcontract p.1
            exact (Homeomorph.Set.prod (B p) (f p.1)).contractibleSpace
          have hTusc : UpperHemicontinuous T := by
            rw [upperHemicontinuous_iff]
            intro p0
            obtain ⟨N, hN, hfN⟩ := (hf_cpt p0.1).isBounded.exists_pos_norm_lt
            have hsubset : f p0.1 ⊆ Metric.ball 0 N := by
              intro z hz
              simpa [Metric.mem_ball, dist_zero_right] using hfN z hz
            have hevent := hf_usc.forall_isOpen p0.1 _ Metric.isOpen_ball hsubset
            have hTbound : ∀ᶠ p in nhds p0,
                T p ⊆ C ×ˢ Metric.closedBall 0 N := by
              filter_upwards [((continuous_fst.tendsto p0).eventually hevent)] with p hp
              intro q hq
              exact ⟨hq.1.1.2, Metric.ball_subset_closedBall (hp hq.2)⟩
            apply UpperHemicontinuousAt.of_sequences
              (hC.prod (isCompact_closedBall (0 : E) N)).isSeqCompact hTbound
            intro p hp q hq q0 hq0
            have hp1 := (continuous_fst.tendsto p0).comp hp
            have hq1 := (continuous_fst.tendsto q0).comp hq0
            have hq2 := (continuous_snd.tendsto q0).comp hq0
            refine ⟨hBgraph p p0 hp (fun m => (q m).1) (fun m => (hq m).1) q0.1 hq1, ?_⟩
            apply ((upperHemicontinuous_iff.mp hf_usc) p0.1).mem_of_tendsto
              (hf_cpt p0.1).isClosed hp1 _ hq2
            exact (Filter.Eventually.of_forall (fun m => (hq m).2)).frequently
          have hneighborhood : ∀ (S : Set (W)),
              IsCompact S → ContractibleSpace S →
              ∀ U, IsOpen U → S ⊆ U →
              ∃ V, IsOpen V ∧ S ⊆ V ∧ ∃ a ∈ S,
                ∃ H : unitInterval × (W) →
                  (W),
                  Continuous H ∧ (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = a) ∧
                  ∀ t z, z ∈ V → H (t, z) ∈ U := by
            intro S hS hSc U hU hSU
            let : TietzeExtension (E) :=
              TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
            let : ContractibleSpace S := hSc
            obtain ⟨a, ⟨h⟩⟩ := id_nullhomotopic S
            let A : Set (unitInterval × (W)) :=
              {p | p.2 ∈ S}
            have hA : IsClosed A := hS.isClosed.preimage continuous_snd
            let g : C(A, W) :=
              ⟨fun p => (h (p.1.1, ⟨p.1.2, p.2⟩) : W),
                by fun_prop⟩
            obtain ⟨G, hG⟩ := g.exists_restrict_eq hA
            have hGS (t : unitInterval) (z : S) : G (t, z) = (h (t, z) :
                W) := by
              exact congrArg (fun k => k ⟨(t, z), z.property⟩) hG
            let H : unitInterval × (W) →
                W := fun p =>
              G p + (1 - (p.1 : ℝ)) • (p.2 - G (0, p.2)) +
                (p.1 : ℝ) • ((a : W) - G (1, p.2))
            have hH : Continuous H := by fun_prop
            have hH0 (z : W) : H (0, z) = z := by
              simp [H]
            have hH1 (z : W) : H (1, z) = a := by
              simp [H]
            have hHS (t : unitInterval) (z : S) : H (t, z) ∈ S := by
              have h0 : G (0, z) = z := by simpa using hGS 0 z
              have h1 : G (1, z) = a := by simpa using hGS 1 z
              simp only [H, h0, h1, sub_self, smul_zero, add_zero]
              rw [hGS]
              exact (h (t, z)).property
            have hpre : Set.univ ×ˢ S ⊆ H ⁻¹' U := by
              intro p hp
              exact hSU (hHS p.1 ⟨p.2, hp.2⟩)
            obtain ⟨J, V, hJ, hV, hIJ, hSV, hJV⟩ :=
              generalized_tube_lemma isCompact_univ hS (hU.preimage hH) hpre
            refine ⟨V, hV, hSV, a, a.property, H, hH, hH0, hH1, ?_⟩
            intro t z hz
            exact hJV ⟨hIJ (Set.mem_univ t), hz⟩
          have hgraph_refine : ∀ O : Set (W × W), IsOpen O →
              (∀ p ∈ D, ∀ q ∈ T p, (p, q) ∈ O) →
              ∃ G : Set (W × W), IsOpen G ∧ (∀ p ∈ D, ∀ q ∈ T p, (p, q) ∈ G) ∧
                ∀ p ∈ D, ∃ A : Set W, IsOpen A ∧ p ∈ A ∧ ∃ a : W,
                  ∃ H : unitInterval × W → W, Continuous H ∧ (∀ z, H (0, z) = z) ∧
                    (∀ z, H (1, z) = a) ∧
                    ∀ p' ∈ A, ∀ q, (p', q) ∈ G → ∀ t, (p', H (t, q)) ∈ O := by
            intro O hO hTO
            have hloc (p : D) : ∃ r : ℝ, 0 < r ∧ ∃ V : Set W, IsOpen V ∧
                ∃ a : W, ∃ H : unitInterval × W → W, Continuous H ∧
                  (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = a) ∧
                  (∀ p' : W, dist p' p < r → T p' ⊆ V) ∧
                  ∀ p' : W, dist p' p < r → ∀ q ∈ V, ∀ t, (p', H (t, q)) ∈ O := by
              have hprod : ({(p : W)} : Set W) ×ˢ T p ⊆ O := by
                rintro ⟨p', q⟩ ⟨hp', hq⟩
                have : p' = p := hp'
                subst p'
                exact hTO p p.property q hq
              obtain ⟨A, B, hA, hB, hpA, hTB, hAB⟩ :=
                generalized_tube_lemma isCompact_singleton (hTcpt p) hO hprod
              obtain ⟨V, hV, hTV, a, ha, H, hH, hH0, hH1, hHV⟩ :=
                hneighborhood (T p) (hTcpt p) (hTcontr p) B hB hTB
              have he := hTusc.forall_isOpen (p : W) V hV hTV
              have hAp : A ∈ nhds (p : W) := hA.mem_nhds (hpA (Set.mem_singleton (p : W)))
              obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and hAp he)
              refine ⟨r, hr, V, hV, a, H, hH, hH0, hH1, ?_, ?_⟩
              · intro p' hp'
                exact (hrp hp').2
              · intro p' hp' q hq t
                exact hAB ⟨(hrp hp').1, hHV t q hq⟩
            choose r hr V hV a H hH hH0 hH1 hrT hrO using hloc
            obtain ⟨I, hI⟩ := hDcpt.elim_finite_subcover
              (fun p : D => Metric.ball (p : W) (r p)) (fun _ => Metric.isOpen_ball) (by
                intro p hp
                exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr ⟨p, hp⟩)⟩)
            obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate hDcpt.isClosed
              (fun i : I => Metric.ball (i.1 : W) (r i.1)) (fun _ => Metric.isOpen_ball) (by
                intro p hp
                obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp (hI hp)
                exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hpi⟩)
            let G : Set (W × W) := ⋂ i : I,
              {pq | pq.1 ∉ tsupport (φ i)} ∪ {pq | pq.2 ∈ V i.1}
            have hGopen : IsOpen G := by
              apply isOpen_iInter_of_finite
              intro i
              exact ((isClosed_tsupport _).preimage continuous_fst).isOpen_compl.union
                ((hV i.1).preimage continuous_snd)
            have hGmem (p q : W) : (p, q) ∈ G ↔ ∀ i : I, p ∈ tsupport (φ i) → q ∈ V i.1 := by
              simp only [G, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
              constructor
              · intro h i hi
                exact (h i).resolve_left (not_not.mpr hi)
              · intro h i
                by_cases hi : p ∈ tsupport (φ i)
                · exact Or.inr (h i hi)
                · exact Or.inl hi
            refine ⟨G, hGopen, ?_, ?_⟩
            · intro p hp q hq
              apply (hGmem p q).mpr
              intro i hi
              exact hrT i.1 p (hφ i hi) hq
            · intro p hp
              obtain ⟨i, hi⟩ := φ.exists_pos hp
              let A : Set W := {p' | 0 < φ i p'}
              have hA : IsOpen A := isOpen_lt continuous_const (φ i).continuous
              refine ⟨A, hA, hi, a i.1, H i.1, hH i.1, hH0 i.1, hH1 i.1, ?_⟩
              intro p' hp' q hq t
              have hsupp : p' ∈ tsupport (φ i) := subset_tsupport _ (ne_of_gt hp')
              exact hrO i.1 p' (hφ i hsupp) q ((hGmem p' q).mp hq i hsupp) t
          have hgraph_extension
              (O G : Set (W × W)) (hG : IsOpen G)
              (hTG : ∀ p ∈ D, ∀ q ∈ T p, (p, q) ∈ G)
              (A : Set W) (a : W) (H : unitInterval × W → W)
              (hH : Continuous H) (hH0 : ∀ z, H (0, z) = z)
              (hH1 : ∀ z, H (1, z) = a)
              (hHO : ∀ p ∈ A, ∀ q, (p, q) ∈ G → ∀ t, (p, H (t, q)) ∈ O)
              (F : Set W) (hF : IsClosed F) (g : C(W, W))
              (hg : ∀ p ∈ F, (p, g p) ∈ G) :
              ∃ g' : C(W, W), (∀ p ∈ F, g' p = g p) ∧
                ∀ p ∈ A ∩ D, (p, g' p) ∈ O := by
            let Z : Set W := {p | (p, g p) ∉ G}
            have hZ : IsClosed Z := (hG.preimage (continuous_id.prodMk g.continuous)).isClosed_compl
            have hFZ : Disjoint F Z := Set.disjoint_left.mpr (fun p hp hz => hz (hg p hp))
            obtain ⟨t, ht0, ht1, htI⟩ := exists_continuous_zero_one_of_isClosed hF hZ hFZ
            let g' : C(W, W) := ⟨fun p => H (⟨t p, htI p⟩, g p),
              hH.comp ((t.continuous.subtype_mk _).prodMk g.continuous)⟩
            refine ⟨g', ?_, ?_⟩
            · intro p hp
              have ht : (⟨t p, htI p⟩ : unitInterval) = 0 := Subtype.ext (ht0 hp)
              change H (⟨t p, htI p⟩, g p) = g p
              rw [ht, hH0]
            · intro p hp
              change (p, H (⟨t p, htI p⟩, g p)) ∈ O
              by_cases hpg : (p, g p) ∈ G
              · exact hHO p hp.1 (g p) hpg _
              · have ht : (⟨t p, htI p⟩ : unitInterval) = 1 := Subtype.ext (ht1 hpg)
                rw [ht, hH1]
                obtain ⟨q, hq⟩ := hTne p
                simpa only [hH1] using hHO p hp.1 q (hTG p hp.2 q hq) 1
          have hpaste {ι : Type} (I : Finset ι) (S : ι → Set W)
              (hS : ∀ i ∈ I, IsClosed (S i))
              (hdis : (I : Set ι).PairwiseDisjoint S)
              (F : Set W) (g : C(W, W)) (g' : ι → C(W, W))
              (hmatch : ∀ i ∈ I, ∀ p ∈ F, g' i p = g p) :
              ∃ g'' : C(W, W), (∀ p ∈ F, g'' p = g p) ∧
                ∀ i ∈ I, ∀ p ∈ S i, g'' p = g' i p := by
            have hcut (i : I) : ∃ t : C(W, ℝ),
                (∀ p ∈ S i, t p = 1) ∧ ∀ j ∈ I, j ≠ i → ∀ p ∈ S j, t p = 0 := by
              let C : Set W := ⋃ j ∈ I.erase i, S j
              have hC : IsClosed C := isClosed_biUnion_finset (fun j hj => hS j (Finset.mem_of_mem_erase hj))
              have hCS : Disjoint C (S i) := by
                apply Set.disjoint_left.mpr
                intro p hp hpi
                obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.mp hp
                exact Set.disjoint_left.mp (hdis (Finset.mem_of_mem_erase hj) i.property
                  (Finset.ne_of_mem_erase hj)) hpj hpi
              obtain ⟨t, ht0, ht1, htI⟩ := exists_continuous_zero_one_of_isClosed hC (hS i i.property) hCS
              refine ⟨t, ht1, ?_⟩
              intro j hj hji p hp
              exact ht0 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hp⟩)
            choose t ht1 ht0 using hcut
            let g'' : C(W, W) := ⟨fun p => g p + ∑ i : I, t i p • (g' i p - g p), by fun_prop⟩
            refine ⟨g'', ?_, ?_⟩
            · intro p hp
              change g p + ∑ i : I, t i p • (g' i p - g p) = g p
              simp only [hmatch _ (Subtype.property _) p hp, sub_self, smul_zero,
                Finset.sum_const_zero, add_zero]
            · intro i hi p hp
              change g p + ∑ j : I, t j p • (g' j p - g p) = g' i p
              rw [Finset.sum_eq_single (⟨i, hi⟩ : I)]
              · simp only [ht1 ⟨i, hi⟩ p hp, one_smul, add_sub_cancel]
              · intro j hj hji
                have hij : i ≠ (j : ι) := by
                  intro hij
                  apply hji
                  exact Subtype.ext hij.symm
                simp only [ht0 j i hi hij p hp, zero_smul]
              · simp
          have hselection : ∀ O : Set (W × W), IsOpen O →
              (∀ p ∈ D, ∀ q ∈ T p, (p, q) ∈ O) →
              ∃ g : C(W, W), ∀ p ∈ D, (p, g p) ∈ O := by
            intro O hO hTO
            obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := W)
            let Q := {U : Set (W × W) // IsOpen U ∧ ∀ p ∈ D, ∀ q ∈ T p, (p, q) ∈ U}
            have hrefine (U : Q) : ∃ G : Q, G.val ⊆ U.val ∧
                ∀ p ∈ D, ∃ A : Set W, IsOpen A ∧ p ∈ A ∧ ∃ a : W,
                  ∃ H : unitInterval × W → W, Continuous H ∧
                  (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = a) ∧
                  ∀ p' ∈ A, ∀ q, (p', q) ∈ G.val → ∀ t, (p', H (t, q)) ∈ U.val := by
              obtain ⟨G, hG, hTG, hloc⟩ := hgraph_refine U.val U.property.1 U.property.2
              refine ⟨⟨G ∩ U.val, hG.inter U.property.1,
                fun p hp q hq => ⟨hTG p hp q hq, U.property.2 p hp q hq⟩⟩,
                Set.inter_subset_right, ?_⟩
              intro p hp
              obtain ⟨A, hA, hpA, a, H, hH, hH0, hH1, hHO⟩ := hloc p hp
              exact ⟨A, hA, hpA, a, H, hH, hH0, hH1,
                fun p' hp' q hq t => hHO p' hp' q hq.1 t⟩
            choose shrink hshrink hlocal using hrefine
            let U : ℕ → Q := fun k => (shrink^[k]) ⟨O, hO, hTO⟩
            have hUrec (k : ℕ) : U (k + 1) = shrink (U k) := by
              simp only [U, Function.iterate_succ_apply']
            have hUsub (k : ℕ) : (U (k + 1)).val ⊆ (U k).val := by
              rw [hUrec]
              exact hshrink (U k)
            have hUlocal (k : ℕ) (p : D) :
                ∃ A : Set W, IsOpen A ∧ (p : W) ∈ A ∧ ∃ a : W,
                  ∃ H : unitInterval × W → W, Continuous H ∧
                  (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = a) ∧
                  ∀ p' ∈ A, ∀ q, (p', q) ∈ (U (k + 1)).val →
                    ∀ t, (p', H (t, q)) ∈ (U k).val := by
              rw [hUrec]
              exact hlocal (U k) p p.property
            choose A hA hpA a H hH hH0 hH1 hHO using fun (k : Fin N) (p : D) => hUlocal k.val p
            have hradius (p : D) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
                ∀ k : Fin N, Metric.closedBall (p : W) r ⊆ A k p := by
              have ho : IsOpen (⋂ k : Fin N, A k p) := isOpen_iInter_of_finite (fun k => hA k p)
              have hp : (p : W) ∈ ⋂ k : Fin N, A k p := Set.mem_iInter.mpr (fun k => hpA k p)
              obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
              refine ⟨min r 1 / 2, half_pos (lt_min hr zero_lt_one), ?_, ?_⟩
              · linarith [min_le_right r 1]
              · intro k q hq
                apply Set.mem_iInter.mp (hball ?_) k
                rw [Metric.mem_ball]
                have hq' := Metric.mem_closedBall.mp hq
                linarith [min_le_left r 1]
            choose r hr hr1 hrA using hradius
            let pack : Besicovitch.BallPackage D W :=
              { c := fun p => p.val, r := r, rpos := hr, r_bound := 1, r_le := hr1 }
            obtain ⟨s, hsdis, hscover⟩ := Besicovitch.exist_disjoint_covering_families hτ hN pack
            let J := {j : Fin N × D // j.2 ∈ s j.1}
            have hcover : D ⊆ ⋃ j : J, Metric.ball (j.val.2 : W) (r j.val.2) := by
              intro p hp
              have hh := hscover (Set.mem_range.mpr ⟨⟨p, hp⟩, rfl⟩)
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hh
              obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hi
              exact Set.mem_iUnion.mpr ⟨⟨(i, q), hq⟩, hpq⟩
            obtain ⟨I, hI⟩ := hDcpt.elim_finite_subcover
              (fun j : J => Metric.ball (j.val.2 : W) (r j.val.2))
              (fun _ => Metric.isOpen_ball) hcover
            let S : J → Set W := fun j => Metric.closedBall (j.val.2 : W) (r j.val.2)
            let F : ℕ → Set W := fun m => D ∩ ⋃ j ∈ I.filter (fun j => j.val.1.val < m), S j
            have hF (m : ℕ) : IsClosed (F m) := hDcpt.isClosed.inter
              (isClosed_biUnion_finset (fun _ _ => Metric.isClosed_closedBall))
            have hbuild : ∀ m : ℕ, m ≤ N →
                ∃ g : C(W, W), ∀ p ∈ F m, (p, g p) ∈ (U (N - m)).val := by
              intro m
              induction m with
              | zero =>
                  intro hm
                  refine ⟨ContinuousMap.const W 0, ?_⟩
                  simp [F]
              | succ m ih =>
                  intro hm
                  obtain ⟨g, hg⟩ := ih (by omega)
                  let k : Fin N := ⟨N - (m + 1), by omega⟩
                  have hk : k.val + 1 = N - m := by dsimp [k]; omega
                  have hg' : ∀ p ∈ F m, (p, g p) ∈ (U (k.val + 1)).val := by
                    simpa only [hk] using hg
                  have hext (j : J) : ∃ g' : C(W, W),
                      (∀ p ∈ F m, g' p = g p) ∧
                      ∀ p ∈ A k j.val.2 ∩ D, (p, g' p) ∈ (U k.val).val := by
                    exact hgraph_extension (U k.val).val (U (k.val + 1)).val
                      (U (k.val + 1)).property.1 (U (k.val + 1)).property.2
                      (A k j.val.2) (a k j.val.2) (H k j.val.2)
                      (hH k j.val.2) (hH0 k j.val.2) (hH1 k j.val.2)
                      (hHO k j.val.2) (F m) (hF m) g hg'
                  choose gs hgsold hgsnew using hext
                  let L := I.filter (fun j => j.val.1.val = m)
                  have hLdis : (L : Set J).PairwiseDisjoint S := by
                    intro j hj l hl hjl
                    have hjm : j.val.1.val = m := (Finset.mem_filter.mp hj).2
                    have hlm : l.val.1.val = m := (Finset.mem_filter.mp hl).2
                    have hc : j.val.1 = l.val.1 := Fin.ext (hjm.trans hlm.symm)
                    have hne : j.val.2 ≠ l.val.2 := by
                      intro heq
                      apply hjl
                      exact Subtype.ext (Prod.ext hc heq)
                    exact hsdis j.val.1 j.property (hc.symm ▸ l.property) hne
                  obtain ⟨g', hg'old, hg'new⟩ := hpaste L S
                    (fun _ _ => Metric.isClosed_closedBall) hLdis (F m) g gs
                    (fun j _ => hgsold j)
                  refine ⟨g', ?_⟩
                  intro p hp
                  have hpD := hp.1
                  obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.mp hp.2
                  have hjI := (Finset.mem_filter.mp hj).1
                  have hjlt := (Finset.mem_filter.mp hj).2
                  by_cases hjm : j.val.1.val < m
                  · have hpold : p ∈ F m := ⟨hpD,
                        Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI, hjm⟩, hpj⟩⟩
                    rw [hg'old p hpold]
                    exact hUsub k.val (hg' p hpold)
                  · have hjeq : j.val.1.val = m := by omega
                    rw [hg'new j (Finset.mem_filter.mpr ⟨hjI, hjeq⟩) p hpj]
                    exact hgsnew j p ⟨hrA j.val.2 k hpj, hpD⟩
            obtain ⟨g, hg⟩ := hbuild N le_rfl
            refine ⟨g, ?_⟩
            intro p hp
            have hpF : p ∈ F N := by
              obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.mp (hI hp)
              exact ⟨hp, Set.mem_iUnion₂.mpr
                ⟨j, Finset.mem_filter.mpr ⟨hj, j.val.1.isLt⟩, Metric.ball_subset_closedBall hpj⟩⟩
            simpa only [Nat.sub_self, U, Function.iterate_zero, id_eq] using hg p hpF
          have hclip : ∀ r : ℝ, 0 < r → ∃ P : E → E, Continuous P ∧
              (∀ x, ‖P x‖ ≤ r) ∧ (∀ x, ‖x‖ ≤ r → P x = x) ∧
              ∀ x y, ‖y‖ ≤ r → dist (P x) y ≤ 2 * dist x y := by
            intro r hr
            let P : E → E := fun x => (r / max r ‖x‖) • x
            have hden (x : E) : 0 < max r ‖x‖ := hr.trans_le (le_max_left _ _)
            have hPc : Continuous P := by
              have hc : Continuous (fun x : E => r / max r ‖x‖) :=
                continuous_const.div (continuous_const.max continuous_norm) (fun x => (hden x).ne')
              exact hc.smul continuous_id
            have hPmem (x : E) : ‖P x‖ ≤ r := by
              simp only [P, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg hr.le (hden x).le)]
              rw [div_mul_eq_mul_div]
              apply (div_le_iff₀ (hden x)).mpr
              exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
            have hPfix (x : E) (hx : ‖x‖ ≤ r) : P x = x := by
              simp [P, max_eq_left hx, hr.ne']
            refine ⟨P, hPc, hPmem, hPfix, ?_⟩
            intro x y hy
            have hmove : dist (P x) x ≤ dist x y := by
              by_cases hx : ‖x‖ ≤ r
              · rw [hPfix x hx, dist_self]
                exact dist_nonneg
              · have hnx : 0 < ‖x‖ := hr.trans (lt_of_not_ge hx)
                have heq : x - P x = (1 - r / ‖x‖) • x := by
                  dsimp [P]
                  rw [max_eq_right (le_of_lt (lt_of_not_ge hx)), sub_smul, one_smul]
                have hnorm : ‖x - P x‖ = ‖x‖ - r := by
                  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg]
                  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hnx.ne']
                  · exact sub_nonneg.mpr (div_le_one_of_le₀ (le_of_lt (lt_of_not_ge hx)) hnx.le)
                rw [dist_comm, dist_eq_norm, hnorm]
                have ht : ‖(x - y) + y‖ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
                rw [sub_add_cancel] at ht
                rw [dist_eq_norm]
                linarith
            calc
              dist (P x) y ≤ dist (P x) x + dist x y := dist_triangle _ _ _
              _ ≤ 2 * dist x y := by linarith
          have hretract : ∃ P : W → W, Continuous P ∧ (∀ p, P p ∈ D) ∧
              ∀ p q, q ∈ D → dist (P p) q ≤ 2 * dist p q := by
            obtain ⟨P1, hP1, hP1mem, hP1fix, hP1dist⟩ := hclip R (hρ0.trans_le hRρ)
            obtain ⟨P2, hP2, hP2mem, hP2fix, hP2dist⟩ := hclip M hM
            let P : W → W := fun p => (P1 p.1, P2 p.2)
            refine ⟨P, (hP1.comp continuous_fst).prodMk (hP2.comp continuous_snd), ?_, ?_⟩
            · intro p
              exact ⟨by simpa [C, Metric.mem_closedBall, dist_zero_right] using hP1mem p.1,
                by simpa [Metric.mem_closedBall, dist_zero_right] using hP2mem p.2⟩
            · intro p q hq
              have hq1 : ‖q.1‖ ≤ R := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hq.1
              have hq2 : ‖q.2‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2
              change max (dist (P1 p.1) q.1) (dist (P2 p.2) q.2) ≤
                2 * max (dist p.1 q.1) (dist p.2 q.2)
              apply max_le
              · exact (hP1dist p.1 q.1 hq1).trans
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
              · exact (hP2dist p.2 q.2 hq2).trans
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          have hBrouwerD : ∀ g : W → W, Continuous g → Set.MapsTo g D D → ∃ p ∈ D, g p = p := by
            have hnoret (d : ℕ) (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (hr : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ContDiffAt ℝ 1 r x)
                (hrange : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖r x‖ = 1)
                (hrfix : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ = 1 → r x = x) : False := open MeasureTheory Set in by
              classical
              let V := EuclideanSpace ℝ (Fin d)
              let C : Set V := Metric.closedBall 0 1
              let B : Set V := Metric.ball 0 1
              have hC : IsCompact C := isCompact_closedBall _ _
              have hDr : ContinuousOn (fderiv ℝ r) C := fun x hx =>
                ((hr x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
              obtain ⟨x, hx, hmax⟩ := hC.exists_isMaxOn (f := fun x => ‖fderiv ℝ r x‖)
                ⟨0, by simp [C]⟩ hDr.norm
              let L : ℝ := ‖fderiv ℝ r x‖ + 1
              have hL : 0 < L := by dsimp [L]; positivity
              have hbound : ∀ x ∈ C, ‖fderiv ℝ r x‖ ≤ L := fun z hz => (hmax hz).trans (by dsimp [L]; linarith)
              have hrlip : LipschitzOnWith ⟨L, hL.le⟩ r C :=
                Convex.lipschitzOnWith_of_nnnorm_fderiv_le
                  (fun z hz => (hr z hz).differentiableAt (by norm_num))
                  (fun z hz => hbound z hz) (convex_closedBall _ _)
              have hpoly : ∃ P : Polynomial ℝ, ∀ t : ℝ, P.eval t =
                  ∫ x in Metric.ball (0 : V) 1,
                    ((1-t) • ContinuousLinearMap.id ℝ V + t • fderiv ℝ r x).det := by
                classical
                let V := EuclideanSpace ℝ (Fin d)
                let C : Set V := Metric.closedBall 0 1
                let B : Set V := Metric.ball 0 1
                letI : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) 1)
                letI : IsFiniteMeasure (volume.restrict B) := ⟨by
                  rw [Measure.restrict_apply_univ]
                  exact measure_ball_lt_top⟩
                let μ : Measure C := (volume.restrict B).comap (Subtype.val : C → V)
                have hi (g : C(C, ℝ)) : Integrable g μ :=
                  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
                let L : C(C, ℝ) →ₗ[ℝ] ℝ :=
                  { toFun := fun g => ∫ x, g x ∂μ
                    map_add' := fun g h => integral_add (hi g) (hi h)
                    map_smul' := fun c g => integral_smul c g }
                let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
                have hDr : ContinuousOn (fderiv ℝ r) C := by
                  intro x hx
                  exact ((hr x hx).continuousAt_fderiv (by simp)).continuousWithinAt
                let A : Matrix (Fin d) (Fin d) C(C, ℝ) := fun i j =>
                  ⟨fun x => b.repr ((fderiv ℝ r x - ContinuousLinearMap.id ℝ V) (b j)) i,
                    (b.coord i).continuous_of_finiteDimensional.comp
                      (((hDr.sub continuousOn_const).comp_continuous continuous_subtype_val
                        (fun x => x.property)).clm_apply continuous_const)⟩
                let p : Polynomial (C(C, ℝ)) :=
                  Matrix.det ((Polynomial.X : Polynomial (C(C, ℝ))) • A.map Polynomial.C +
                    (1 : Matrix (Fin d) (Fin d) C(C, ℝ)).map Polynomial.C)
                let P : Polynomial ℝ := p.sum (fun k c => Polynomial.monomial k (L c))
                have heval (t : ℝ) : P.eval t = L (p.eval (ContinuousMap.const C t)) := by
                  simp only [P, Polynomial.sum_def, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
                  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
                  apply Finset.sum_congr rfl
                  intro k hk
                  have hm : p.coeff k * (ContinuousMap.const C t) ^ k = t ^ k • p.coeff k := by
                    ext x
                    simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.const_apply,
                      ContinuousMap.smul_apply, smul_eq_mul]
                    ring
                  rw [hm, map_smul]
                  ring
                have hmatrix (t : ℝ) (x : C) : p.eval (ContinuousMap.const C t) x =
                    ((1-t) • ContinuousLinearMap.id ℝ V + t • fderiv ℝ r x).det := by
                  let ev := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom
                  change ev (p.eval (ContinuousMap.const C t)) = _
                  rw [← Polynomial.eval₂_at_apply]
                  change (Polynomial.eval₂RingHom ev t) _ = _
                  rw [RingHom.map_det]
                  change _ = LinearMap.det (((1-t) • ContinuousLinearMap.id ℝ V + t • fderiv ℝ r x).toLinearMap)
                  rw [← LinearMap.det_toMatrix b]
                  congr 1
                  ext i j
                  by_cases hij : i = j
                  · subst j
                    simp [A, ev, Matrix.map, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
                      LinearMap.toMatrix_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
                    have hid : b.repr ((ContinuousLinearMap.id ℝ V) (b i)) i = 1 := by
                      change b.repr (b i) i = 1
                      simp
                    rw [hid]
                    ring
                  · simp [A, ev, Matrix.map, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
                      LinearMap.toMatrix_apply, ContinuousLinearMap.id_apply, map_add, map_smul, hij, Ne.symm hij]
                    have hid : b.repr ((ContinuousLinearMap.id ℝ V) (b j)) i = 0 := by
                      change b.repr (b j) i = 0
                      simp [hij, Ne.symm hij]
                    rw [hid]
                    ring
                refine ⟨P, fun t => ?_⟩
                rw [heval]
                change (∫ x : C, (p.eval (ContinuousMap.const C t)) x ∂μ) = _
                simp_rw [hmatrix]
                dsimp [μ]
                rw [integral_subtype_comap (show MeasurableSet C from Metric.isClosed_closedBall.measurableSet)
                  (fun z : V => ((1-t) • ContinuousLinearMap.id ℝ V + t • fderiv ℝ r z).det)]
                rw [Measure.restrict_restrict (show MeasurableSet C from Metric.isClosed_closedBall.measurableSet)]
                have hCB : C ∩ B = B := Set.inter_eq_right.mpr Metric.ball_subset_closedBall
                rw [hCB]
              have hsmall : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc 0 ε,
                  Set.InjOn (fun x => (1-t) • x + t • r x) C ∧
                  (fun x => (1-t) • x + t • r x) '' C = C := by
                classical
                have hclip : ∃ P : V → V, LipschitzWith 2 P ∧
                    (∀ x, ‖P x‖ ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → P x = x) ∧
                    ∀ x, P x = (max 1 ‖x‖)⁻¹ • x := by
                  let P : V → V := fun x => (max 1 ‖x‖)⁻¹ • x
                  have hden (x : V) : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
                  have hfix (x : V) (hx : ‖x‖ ≤ 1) : P x = x := by simp [P, max_eq_left hx]
                  refine ⟨P, ?_, ?_, hfix, fun _ => rfl⟩
                  · apply LipschitzWith.of_dist_le_mul
                    intro x y
                    wlog hxy : max 1 ‖x‖ ≤ max 1 ‖y‖ generalizing x y
                    · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
                    let a : ℝ := max 1 ‖x‖
                    let b : ℝ := max 1 ‖y‖
                    have ha : 0 < a := hden x
                    have hb : 0 < b := hden y
                    have hab : a ≤ b := hxy
                    have hxa : ‖x‖ ≤ a := le_max_right _ _
                    have h1b : 1 ≤ b := le_max_left _ _
                    have hba : b - a ≤ ‖x - y‖ := by
                      have hh : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
                        have := norm_add_le x (y - x)
                        rw [← add_sub_assoc, add_sub_cancel_left, norm_sub_rev] at this
                        exact this
                      have hbound : b ≤ a + ‖x - y‖ := max_le
                        (by linarith [le_max_left (1 : ℝ) ‖x‖, norm_nonneg (x-y)])
                        (by linarith)
                      linarith
                    have heq : P x - P y = b⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • x := by
                      dsimp [P, a, b]
                      module
                    have hcoef : 0 ≤ a⁻¹ - b⁻¹ := sub_nonneg.mpr (inv_le_inv₀ hb ha |>.mpr hab)
                    have hterm : (a⁻¹ - b⁻¹) * ‖x‖ ≤ (b - a) / b := by
                      calc
                        _ ≤ (a⁻¹ - b⁻¹) * a := mul_le_mul_of_nonneg_left hxa hcoef
                        _ = _ := by field_simp
                    rw [dist_eq_norm, heq]
                    calc
                      _ ≤ ‖b⁻¹ • (x - y)‖ + ‖(a⁻¹ - b⁻¹) • x‖ := norm_add_le _ _
                      _ = b⁻¹ * ‖x - y‖ + (a⁻¹ - b⁻¹) * ‖x‖ := by
                        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.le, abs_of_nonneg hcoef]
                      _ ≤ (‖x - y‖ + (b - a)) / b := by
                        calc
                          _ ≤ b⁻¹ * ‖x-y‖ + (b-a)/b := add_le_add_right hterm _
                          _ = _ := by ring
                      _ ≤ (2 * ‖x-y‖) / b := (div_le_div_iff_of_pos_right hb).mpr (by linarith)
                      _ ≤ 2 * dist x y := by
                        rw [dist_eq_norm]
                        exact div_le_self (by positivity) h1b
                  · intro x
                    simp only [P, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hden x)]
                    exact (inv_mul_le_one₀ (hden x)).mpr (le_max_right _ _)
                obtain ⟨P, hPlip, hPnorm, hPfix, hPdef⟩ := hclip
                let C : Set V := Metric.closedBall 0 1
                letI : CompleteSpace C := Metric.isClosed_closedBall.isComplete.completeSpace_coe
                let ε : ℝ := 1 / (8 * (L + 1))
                have hε : 0 < ε := by dsimp [ε]; positivity
                have hεmul : ε * (8 * (L + 1)) = 1 := by
                  dsimp [ε]
                  exact div_mul_cancel₀ _ (by positivity)
                refine ⟨ε, hε, ?_⟩
                intro t ht
                have ht0 : 0 ≤ t := ht.1
                have htbound : t * (8 * (L + 1)) ≤ 1 := by nlinarith [ht.2]
                have h1t : 0 < 1 - t := by nlinarith
                have hc : 2 * t * L / (1 - t) < 1 := by
                  apply (div_lt_one h1t).mpr
                  nlinarith
                let F : V → V := fun x => (1-t) • x + t • r x
                have hinj : Set.InjOn F C := by
                  intro x hx y hy heq
                  have he : (1-t) • (x-y) = -t • (r x - r y) := by
                    rw [neg_smul]
                    apply eq_neg_iff_add_eq_zero.mpr
                    calc
                      _ = F x - F y := by dsimp [F]; module
                      _ = 0 := sub_eq_zero.mpr heq
                  have hn := congrArg norm he
                  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos h1t, abs_neg,
                    abs_of_nonneg ht0] at hn
                  have hb := hrlip.dist_le_mul x hx y hy
                  rw [dist_eq_norm, dist_eq_norm] at hb
                  change ‖r x-r y‖ ≤ L * ‖x-y‖ at hb
                  have htL : t*L < 1-t := by nlinarith
                  have : ‖x-y‖ = 0 := by
                    by_contra hne
                    have hp : 0 < ‖x-y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
                    have := mul_lt_mul_of_pos_right htL hp
                    nlinarith [mul_le_mul_of_nonneg_left hb ht0]
                  exact sub_eq_zero.mp (norm_eq_zero.mp this)
                have hself : Set.MapsTo F C C := by
                  intro x hx
                  have hxnorm : ‖x‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hx
                  have hrr := hrange x hx
                  have hh := norm_add_le ((1-t) • x) (t • r x)
                  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos h1t, abs_of_nonneg ht0, hrr] at hh
                  rw [Metric.mem_closedBall, dist_zero_right]
                  exact hh.trans (by nlinarith)
                have hsurj : C ⊆ F '' C := by
                  intro y hy
                  let Q : C → C := fun x =>
                    ⟨P ((1-t)⁻¹ • (y - t • r x)), by
                      simpa [C, Metric.mem_closedBall, dist_zero_right] using hPnorm ((1-t)⁻¹ • (y-t •r x))⟩
                  let K : NNReal := ⟨2*t*L/(1-t), by positivity⟩
                  have hQ : ContractingWith K Q := by
                    refine ⟨hc, LipschitzWith.of_dist_le_mul (fun x z => ?_)⟩
                    change dist (P ((1-t)⁻¹ • (y-t •r x))) (P ((1-t)⁻¹ • (y-t •r z))) ≤ _
                    calc
                      _ ≤ 2 * dist ((1-t)⁻¹ • (y-t •r x)) ((1-t)⁻¹ • (y-t •r z)) := hPlip.dist_le_mul _ _
                      _ = (2*t/(1-t)) * dist (r x) (r z) := by
                        simp only [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos h1t,
                          dist_sub_left, abs_of_nonneg ht0]
                        ring
                      _ ≤ (2*t/(1-t)) * (L * dist (x : V) z) :=
                        mul_le_mul_of_nonneg_left (hrlip.dist_le_mul x x.property z z.property) (by positivity)
                      _ = (K : ℝ) * dist x z := by
                        change _ = (2*t*L/(1-t)) * dist (x : V) z
                        ring
                  letI : Nonempty C := ⟨⟨0, by simp [C]⟩⟩
                  let x : C := ContractingWith.fixedPoint Q hQ
                  have hx : Q x = x := hQ.fixedPoint_isFixedPt
                  let u : V := (1-t)⁻¹ • (y-t •r x)
                  have hpu : P u = (x : V) := congrArg Subtype.val hx
                  have hu : (1-t) • u = y - t •r x := by
                    dsimp [u]
                    rw [smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
                  have hufix : u = (x : V) := by
                    by_cases hun : ‖u‖ ≤ 1
                    · rwa [hPfix u hun] at hpu
                    · have hunpos : 0 < ‖u‖ := lt_trans zero_lt_one (lt_of_not_ge hun)
                      have hxu : (x : V) = ‖u‖⁻¹ • u := by
                        rw [hPdef, max_eq_right (le_of_not_ge hun)] at hpu
                        exact hpu.symm
                      have hxnorm : ‖(x : V)‖ = 1 := by
                        rw [hxu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hunpos,
                          inv_mul_cancel₀ hunpos.ne']
                      have hrx : r x = x := hrfix x x.property hxnorm
                      have hux : u = ‖u‖ • (x : V) := by
                        rw [hxu, smul_smul, mul_inv_cancel₀ hunpos.ne', one_smul]
                      have hyx : y = ((1-t)*‖u‖+t) • (x : V) := by
                        calc
                          y = (1-t) • u + t • r x := ((eq_sub_iff_add_eq).mp hu).symm
                          _ = _ := by rw [hrx]; nth_rw 1 [hux]; module
                      have hcoef : 1 < (1-t)*‖u‖+t := by nlinarith [lt_of_not_ge hun]
                      have hynorm : ‖y‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hy
                      rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hcoef), hxnorm, mul_one] at hynorm
                      exact (not_lt_of_ge hynorm hcoef).elim
                  refine ⟨x, x.property, ?_⟩
                  rw [hufix] at hu
                  dsimp [F]
                  exact (eq_sub_iff_add_eq).mp hu
                exact ⟨hinj, Set.Subset.antisymm (Set.image_subset_iff.mpr hself) hsurj⟩
              obtain ⟨ε, hε, hsmall⟩ := hsmall
              let η : ℝ := min ε (1 / (2*(L+1)))
              have hη : 0 < η := lt_min hε (by positivity)
              have hηε : η ≤ ε := min_le_left _ _
              have htbound (t : ℝ) (ht : t ∈ Set.Icc 0 η) : t*(L+1) ≤ 1/2 := by
                have ht' : t ≤ 1 / (2*(L+1)) := ht.2.trans (min_le_right _ _)
                have hmul := (le_div_iff₀ (show 0 < 2*(L+1) by positivity)).mp ht'
                linarith
              let D : ℝ → V → V →L[ℝ] V := fun t x =>
                (1-t) • ContinuousLinearMap.id ℝ V + t • fderiv ℝ r x
              have hdetne (t : ℝ) (ht : t ∈ Set.Icc 0 η) (x : V) (hx : x ∈ C) : (D t x).det ≠ 0 := by
                have ht0 := ht.1
                have ht1 : 0 < 1-t := by nlinarith [htbound t ht]
                have htL : t*L < 1-t := by nlinarith [htbound t ht]
                change LinearMap.det (D t x).toLinearMap ≠ 0
                intro hz
                have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
                apply hker
                apply LinearMap.ker_eq_bot.mpr
                intro v w hvw
                change (D t x) v = (D t x) w at hvw
                have hzero : D t x (v-w) = 0 := by rw [map_sub, hvw, sub_self]
                have he : (1-t) • (v-w) = -t • (fderiv ℝ r x (v-w)) := by
                  change (1-t) • (v-w) + t • (fderiv ℝ r x (v-w)) = 0 at hzero
                  simpa only [neg_smul] using eq_neg_iff_add_eq_zero.mpr hzero
                have hn := congrArg norm he
                simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht1, abs_neg, abs_of_nonneg ht0] at hn
                have hb' := (fderiv ℝ r x).le_opNorm (v-w)
                have hb'' : ‖fderiv ℝ r x (v-w)‖ ≤ L * ‖v-w‖ := hb'.trans
                  (mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _))
                have heq : ‖v-w‖ = 0 := by
                  by_contra hh
                  have hp : 0 < ‖v-w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
                  have := mul_lt_mul_of_pos_right htL hp
                  nlinarith [mul_le_mul_of_nonneg_left hb'' ht0]
                exact sub_eq_zero.mp (norm_eq_zero.mp heq)
              have hdetpos (t : ℝ) (ht : t ∈ Set.Icc 0 η) (x : V) (hx : x ∈ C) : 0 < (D t x).det := by
                have hct : Continuous (fun u : ℝ => (D u x).det) :=
                  ContinuousLinearMap.continuous_det.comp (by dsimp [D]; fun_prop)
                have h0 : (D 0 x).det = 1 := by simp [D, ContinuousLinearMap.det]
                by_contra hh
                have hh' : (D t x).det ≤ 0 := le_of_not_gt hh
                obtain ⟨u, hu, hdu⟩ := intermediate_value_Icc' ht.1 hct.continuousOn
                  (show (0 : ℝ) ∈ Set.Icc (D t x).det (D 0 x).det from ⟨hh', by rw [h0]; norm_num⟩)
                exact hdetne u ⟨hu.1, hu.2.trans ht.2⟩ x hx hdu
              let vol : ℝ := ∫ x : V in B, (1 : ℝ)
              have hvol : 0 < vol := by
                dsimp [vol]
                simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
                change 0 < ((volume.restrict B) Set.univ).toReal
                rw [Measure.restrict_apply_univ]
                exact ENNReal.toReal_pos (Metric.measure_ball_pos (μ := volume) (0 : V) zero_lt_one).ne' measure_ball_lt_top.ne
              obtain ⟨P, hP⟩ := hpoly
              have hconstant (t : ℝ) (ht : t ∈ Set.Icc 0 η) : P.eval t = vol := by
                obtain ⟨hinj, himage⟩ := hsmall t ⟨ht.1, ht.2.trans hηε⟩
                let F : V → V := fun x => (1-t) • x + t • r x
                have ht1 : 0 < 1-t := by nlinarith [htbound t ht]
                have hFB : F '' B = B := by
                  apply Set.Subset.antisymm
                  · rintro y ⟨x, hx, rfl⟩
                    have hxn : ‖x‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
                    have hrc := hrange x (Metric.ball_subset_closedBall hx)
                    have hh := norm_add_le ((1-t) • x) (t • r x)
                    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht1, abs_of_nonneg ht.1, hrc] at hh
                    rw [Metric.mem_ball, dist_zero_right]
                    exact hh.trans_lt (by nlinarith)
                  · intro y hy
                    have hyC : y ∈ C := Metric.ball_subset_closedBall hy
                    rw [← himage] at hyC
                    obtain ⟨x, hx, hxy⟩ := hyC
                    refine ⟨x, ?_, hxy⟩
                    have hxn : ‖x‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hx
                    rw [Metric.mem_ball, dist_zero_right]
                    by_contra hn
                    have heq : ‖x‖ = 1 := le_antisymm hxn (le_of_not_gt hn)
                    have hrr := hrfix x hx heq
                    have hxfix : (1-t) • x + t • r x = x := by rw [hrr, ← add_smul]; simp
                    change (1-t) • x + t • r x = y at hxy
                    rw [hxfix] at hxy
                    have hyn : ‖y‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hy
                    rw [← hxy, heq] at hyn
                    linarith
                have hderiv (x : V) (hx : x ∈ B) : HasFDerivWithinAt F (D t x) B x := by
                  exact (((hasFDerivAt_id x).const_smul (1-t)).add
                    (((hr x (Metric.ball_subset_closedBall hx)).differentiableAt (by norm_num)).hasFDerivAt.const_smul t)).hasFDerivWithinAt
                have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume
                  (show MeasurableSet B from Metric.isOpen_ball.measurableSet)
                  hderiv (hinj.mono Metric.ball_subset_closedBall) (fun _ : V => (1 : ℝ))
                rw [hFB] at hjac
                rw [hP]
                change (∫ x in B, (D t x).det) = _
                change (∫ x in B, (D t x).det) = (∫ x in B, (1 : ℝ))
                rw [hjac]
                apply integral_congr_ae
                filter_upwards [ae_restrict_mem (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] with x hx
                simp only [smul_eq_mul, mul_one, abs_of_pos (hdetpos t ht x (Metric.ball_subset_closedBall hx))]
              have hPconst : P = Polynomial.C vol := by
                apply Polynomial.eq_of_infinite_eval_eq
                apply (Set.Ioo_infinite hη).mono
                intro t ht
                simpa using hconstant t ⟨ht.1.le, ht.2.le⟩
              have hdetzero (x : V) (hx : x ∈ B) : (fderiv ℝ r x).det = 0 := by
                by_contra hne
                have hinj : Function.Injective (fderiv ℝ r x) := by
                  apply LinearMap.ker_eq_bot.mp
                  by_contra hh
                  exact hne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hh)
                obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hinj (r x)
                have hdr := ((hr x (Metric.ball_subset_closedBall hx)).differentiableAt (by norm_num)).hasFDerivAt
                have hs := hdr.inner ℝ hdr
                have hc : HasFDerivAt (fun z : V => ⟪r z, r z⟫) (0 : V →L[ℝ] ℝ) x := by
                  apply (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
                  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
                  rw [real_inner_self_eq_norm_sq, hrange z (Metric.ball_subset_closedBall hz)]
                  norm_num
                have he := congrArg (fun f : V →L[ℝ] ℝ => f v) (hs.unique hc)
                simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
                  ContinuousLinearMap.zero_apply] at he
                simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply] at he
                change (fderiv ℝ r x) v = r x at hv
                rw [hv] at he
                have hnorm := hrange x (Metric.ball_subset_closedBall hx)
                simpa [real_inner_self_eq_norm_sq, hnorm] using he
              have hP1 : P.eval 1 = 0 := by
                rw [hP]
                have heq (x : V) : ((1-(1:ℝ)) • ContinuousLinearMap.id ℝ V + (1:ℝ) • fderiv ℝ r x) = fderiv ℝ r x := by module
                simp_rw [heq]
                apply integral_eq_zero_of_ae
                filter_upwards [ae_restrict_mem (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] with x hx
                simpa only [zero_smul, zero_add, Pi.zero_apply] using hdetzero x hx
              rw [hPconst, Polynomial.eval_C] at hP1
              exact hvol.ne' hP1
            have hunit (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (hg : Continuous g) (hmap : Set.MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1)) :
                ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, g x = x := by
              have hret (d : ℕ) (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                  (hh : ContDiff ℝ 1 h)
                  (hbound : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖h x‖ < 1)
                  (hne : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, x-h x ≠ 0) :
                  ∃ r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
                    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ContDiffAt ℝ 1 r x) ∧
                    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖r x‖ = 1) ∧
                    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ = 1 → r x = x := by
                let V := EuclideanSpace ℝ (Fin d)
                let C : Set V := Metric.closedBall 0 1
                let v : V → V := fun x => x - h x
                let a : V → ℝ := fun x => ⟪h x, v x⟫
                let b : V → ℝ := fun x => ‖v x‖ ^ 2
                let c : V → ℝ := fun x => 1 - ‖h x‖ ^ 2
                let Δ : V → ℝ := fun x => (a x)^2 + c x * b x
                let T : V → ℝ := fun x => (-a x + Real.sqrt (Δ x)) / b x
                let r : V → V := fun x => h x + T x • v x
                have hb (x : V) (hx : x ∈ C) : 0 < b x := by
                  dsimp [b, v]
                  exact sq_pos_of_pos (norm_pos_iff.mpr (hne x hx))
                have hc (x : V) (hx : x ∈ C) : 0 < c x := by
                  have hhx := hbound x hx
                  dsimp [c]
                  nlinarith [norm_nonneg (h x)]
                have hΔ (x : V) (hx : x ∈ C) : 0 < Δ x := by
                  dsimp [Δ]
                  nlinarith [sq_nonneg (a x), mul_pos (hc x hx) (hb x hx)]
                have hroot (x : V) (hx : x ∈ C) : b x * (T x)^2 + 2*a x*T x = c x := by
                  have hs := Real.sq_sqrt (hΔ x hx).le
                  dsimp [T]
                  apply (mul_right_cancel₀ (hb x hx).ne')
                  field_simp [(hb x hx).ne']
                  dsimp only [Δ] at *
                  nlinarith
                have hnormsq (x : V) : ‖r x‖ ^ 2 = ‖h x‖ ^ 2 + 2 * a x * T x + b x * (T x)^2 := by
                  dsimp [r, a, b]
                  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
                  rw [mul_pow, sq_abs]
                  ring
                refine ⟨r, ?_, ?_, ?_⟩
                · intro x hx
                  have hv : ContDiffAt ℝ 1 v x := contDiffAt_id.sub hh.contDiffAt
                  have ha : ContDiffAt ℝ 1 a x := hh.contDiffAt.inner ℝ hv
                  have hbb : ContDiffAt ℝ 1 b x := hv.norm_sq ℝ
                  have hcc : ContDiffAt ℝ 1 c x := contDiffAt_const.sub (hh.contDiffAt.norm_sq ℝ)
                  have hdd : ContDiffAt ℝ 1 Δ x := (ha.pow 2).add (hcc.mul hbb)
                  exact hh.contDiffAt.add (((ha.neg.add (hdd.sqrt (hΔ x hx).ne')).div hbb (hb x hx).ne').smul hv)
                · intro x hx
                  have hsq := hnormsq x
                  have heq := hroot x hx
                  dsimp [c] at heq
                  nlinarith [norm_nonneg (r x)]
                · intro x hx hxn
                  have heq : b x + 2*a x = c x := by
                    have he : h x + v x = x := by dsimp [v]; abel
                    have hs := congrArg (fun z : V => ‖z‖^2) he
                    rw [norm_add_sq_real] at hs
                    dsimp [a, b, c]
                    rw [hxn] at hs
                    nlinarith
                  have hab : 0 < a x + b x := by linarith [hb x hx, hc x hx]
                  have hd : Δ x = (a x + b x)^2 := by
                    dsimp [Δ]
                    rw [← heq]
                    ring
                  have ht : T x = 1 := by
                    dsimp [T]
                    rw [hd, Real.sqrt_sq (hab.le)]
                    field_simp [(hb x hx).ne'] <;> ring
                  dsimp [r]
                  rw [ht, one_smul]
                  dsimp [v]
                  abel
              classical
              let V := EuclideanSpace ℝ (Fin d)
              let C : Set V := Metric.closedBall 0 1
              by_contra hn
              push_neg at hn
              have hC : IsCompact C := isCompact_closedBall _ _
              obtain ⟨a, ha, hmin⟩ := hC.exists_isMinOn (f := fun x => ‖g x - x‖)
                ⟨0, by simp [C]⟩ ((hg.sub continuous_id).norm.continuousOn)
              let δ : ℝ := ‖g a-a‖
              have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hn a ha))
              let ε : ℝ := min δ 1 / 8
              have hε : 0 < ε := by dsimp [ε]; positivity
              have hεδ : 8*ε ≤ δ := by dsimp [ε]; linarith [min_le_left δ 1]
              have hd := ContinuousMap.dense_setOfPred_contDiff (⟨g, hg⟩ : C(V,V))
              rw [mem_closure_iff_nhds_basis
                (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)] at hd
              simp only [Prod.forall, Set.mem_setOf_eq, and_imp] at hd
              obtain ⟨h, hhdiff, hclose⟩ := hd C ε hC hε
              change ∀ x ∈ C, dist (h x) (g x) < ε at hclose
              let s : ℝ := 1 / (1+2*ε)
              have hs : 0 < s := by dsimp [s]; positivity
              have hsb : s*(1+2*ε) = 1 := by dsimp [s]; field_simp
              have hslt : s < 1 := by nlinarith
              have hsb' : s*(1+ε) < 1 := by nlinarith
              let h' : V → V := fun x => s • h x
              have h'cont : ContDiff ℝ 1 h' := (hhdiff.of_le (by norm_num)).const_smul s
              have hhnorm (x : V) (hx : x ∈ C) : ‖h x‖ ≤ 1+ε := by
                have hgx : ‖g x‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hmap hx
                have ht := norm_add_le (h x-g x) (g x)
                rw [sub_add_cancel] at ht
                have hd := hclose x hx
                rw [dist_eq_norm] at hd
                linarith
              have h'bound (x : V) (hx : x ∈ C) : ‖h' x‖ < 1 := by
                dsimp [h']
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
                exact (mul_le_mul_of_nonneg_left (hhnorm x hx) hs.le).trans_lt hsb'
              have hmove (x : V) (hx : x ∈ C) : dist (h' x) (h x) ≤ 2*ε := by
                have hsnon : 0 ≤ 1-s := by linarith
                rw [dist_eq_norm]
                have heq : h' x - h x = (s-1) • h x := by dsimp [h']; module
                rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : s-1 ≤ 0)]
                calc
                  _ = (1-s)*‖h x‖ := by ring
                  _ ≤ (1-s)*(1+ε) := mul_le_mul_of_nonneg_left (hhnorm x hx) hsnon
                  _ = (2*ε) * (s*(1+ε)) := by nlinarith [hsb]
                  _ ≤ 2*ε := by nlinarith [mul_le_mul_of_nonneg_left hsb'.le (show 0 ≤ 2*ε by positivity)]
              have h'ne (x : V) (hx : x ∈ C) : x-h' x ≠ 0 := by
                intro heq
                have heq' : h' x = x := (sub_eq_zero.mp heq).symm
                have ht := dist_triangle (h' x) (h x) (g x)
                have hc := hclose x hx
                have hm := hmove x hx
                rw [heq'] at hm
                rw [heq', dist_eq_norm, norm_sub_rev] at ht
                have hlow : δ ≤ ‖g x-x‖ := hmin hx
                linarith
              obtain ⟨r, hr, hrange, hrfix⟩ := hret d h' h'cont h'bound h'ne
              exact hnoret d r hr hrange hrfix
            intro g hg hgd
            obtain ⟨P, hP, hPD, hPdist⟩ := hretract
            have hPfix (q : W) (hq : q ∈ D) : P q = q := by
              apply dist_eq_zero.mp
              apply le_antisymm
              · simpa only [dist_self, mul_zero] using hPdist q q hq
              · exact dist_nonneg
            let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
            let e : W ≃L[ℝ] V := toEuclidean
            obtain ⟨A, hA, hbound⟩ := (hDcpt.image e.continuous).isBounded.exists_pos_norm_lt
            let G : V → V := fun u => A⁻¹ • e (g (P (e.symm (A • u))))
            have hG : Continuous G := by dsimp [G]; fun_prop
            have hGself : Set.MapsTo G (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
              intro u hu
              rw [Metric.mem_closedBall, dist_zero_right]
              change ‖A⁻¹ • e (g (P (e.symm (A • u))))‖ ≤ 1
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hA]
              apply (inv_mul_le_one₀ hA).mpr
              exact (hbound _ (Set.mem_image_of_mem e (hgd (hPD _)))).le
            obtain ⟨u, hu, hGu⟩ := hunit (Module.finrank ℝ W) G hG hGself
            let q : W := e.symm (A • u)
            have heq : g (P q) = q := by
              apply e.injective
              have hh := congrArg (fun z : V => A • z) hGu
              dsimp [G] at hh
              rw [smul_smul, mul_inv_cancel₀ hA.ne', one_smul] at hh
              simpa only [q, e.apply_symm_apply] using hh
            have hqD : q ∈ D := by rw [← heq]; exact hgd (hPD q)
            refine ⟨q, hqD, ?_⟩
            simpa only [hPfix q hqD] using heq
          have hbridge (η : ℝ) (hη : 0 < η)
              (hBrouwer : ∀ g : W → W, Continuous g → Set.MapsTo g D D → ∃ p ∈ D, g p = p)
              (hselect : ∃ g : W → W, Continuous g ∧ ∀ p ∈ D,
                ∃ p' ∈ D, ∃ q ∈ T p', dist p p' < η / 4 ∧ dist (g p) q < η / 4) :
              ∃ p ∈ D, ∃ q ∈ T p, dist p q < η := by
            obtain ⟨P, hP, hPD, hPdist⟩ := hretract
            obtain ⟨g, hg, hgs⟩ := hselect
            obtain ⟨p, hp, hfix⟩ := hBrouwer (P ∘ g) (hP.comp hg) (fun p _ => hPD (g p))
            obtain ⟨p', hp', q, hq, hpp', hgq⟩ := hgs p hp
            have hqD : q ∈ D := hTself p' hp' hq
            have hdist := hPdist (g p) q hqD
            change P (g p) = p at hfix
            rw [hfix] at hdist
            refine ⟨p', hp', q, hq, ?_⟩
            have ht := dist_triangle p' p q
            rw [dist_comm p' p] at ht
            linarith
          have happrox : ∀ η : ℝ, 0 < η → ∃ p ∈ D, ∃ q ∈ T p, dist p q < η := by
            intro η hη
            let O : Set (W × W) := ⋃ p' : D, ⋃ q ∈ T (p' : W),
              Metric.ball (p' : W) (η / 4) ×ˢ Metric.ball q (η / 4)
            have hOopen : IsOpen O := by
              exact isOpen_iUnion fun p' => isOpen_iUnion fun q => isOpen_iUnion fun _ =>
                Metric.isOpen_ball.prod Metric.isOpen_ball
            have hOmem (p z : W) : (p, z) ∈ O ↔
                ∃ p' ∈ D, ∃ q ∈ T p', dist p p' < η / 4 ∧ dist z q < η / 4 := by
              simp only [O, Set.mem_iUnion, Set.mem_prod, Metric.mem_ball]
              constructor
              · rintro ⟨p', q, hq, hp, hz⟩
                exact ⟨p', p'.property, q, hq, hp, hz⟩
              · rintro ⟨p', hp', q, hq, hp, hz⟩
                exact ⟨⟨p', hp'⟩, q, hq, hp, hz⟩
            have hTO : ∀ p ∈ D, ∀ q ∈ T p, (p, q) ∈ O := by
              intro p hp q hq
              apply (hOmem p q).mpr
              exact ⟨p, hp, q, hq, by simpa using (show (0 : ℝ) < η / 4 by positivity),
                by simpa using (show (0 : ℝ) < η / 4 by positivity)⟩
            apply hbridge η hη hBrouwerD
            obtain ⟨g, hg⟩ := hselection O hOopen hTO
            exact ⟨g, g.continuous, fun p hp => (hOmem p (g p)).mp (hg p hp)⟩
          have hfp : ∃ p ∈ D, p ∈ T p := by
            have hpos (m : ℕ) : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
            choose p hp q hq hd using fun m : ℕ => happrox _ (hpos m)
            obtain ⟨p0, hp0, φ, hφ, hpp⟩ := hDcpt.tendsto_subseq hp
            have hdist : Filter.Tendsto (fun m => dist (p (φ m)) (q (φ m)))
                Filter.atTop (nhds 0) := by
              apply squeeze_zero (fun m => dist_nonneg) (fun m => (hd (φ m)).le)
              exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
            have hqq : Filter.Tendsto (q ∘ φ) Filter.atTop (nhds p0) := by
              apply tendsto_of_tendsto_of_dist hpp
              simpa only [Function.comp_apply, dist_comm] using hdist
            refine ⟨p0, hp0, ?_⟩
            apply ((upperHemicontinuous_iff.mp hTusc) p0).mem_of_tendsto
              (hTcpt p0).isClosed hpp _ hqq
            exact (Filter.Eventually.of_forall (fun m => hq (φ m))).frequently
          obtain ⟨p, hpD, hpT⟩ := hfp
          have htr : ∀ z ∈ K p.1 ∩ Metric.closedBall 0 R, 0 ≤ ⟪z - p.1, p.2⟫ := by
            intro z hz
            have hi := hpT.1.2 z hz
            rw [inner_sub_left, real_inner_comm p.2 z, real_inner_comm p.2 p.1]
            exact sub_nonneg.mpr hi
          refine ⟨p.1, p.2, hpT.1.1.1, hpT.2, ?_⟩
          by_cases hnorm : ‖p.1‖ < R
          · exact hext R p.1 p.1 p.2 hnorm hpT.1.1.1 htr
          · have ho := hout p.1 hpT.1.1.1 (le_of_not_gt hnorm) p.2 hpT.2
            have hi := htr x0 ⟨hx0 p.1, hx0C⟩
            have heq : ⟪x0 - p.1, p.2⟫ = 0 := by
              rw [← neg_sub p.1 x0, inner_neg_left] at hi ⊢
              linarith
            have htr0 : ∀ z ∈ K p.1 ∩ Metric.closedBall 0 R, 0 ≤ ⟪z - x0, p.2⟫ := by
              intro z hz
              have hi := htr z hz
              rw [inner_sub_left] at hi heq ⊢
              linarith
            have hg := hext R p.1 x0 p.2 hxR (hx0 p.1) htr0
            intro z hz
            have hi := hg z hz
            rw [inner_sub_left] at hi heq ⊢
            linarith
      )
