-- Prove2me | solution 1 for Besicovitch.row_obstruction_excludes_root_triangle_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:38.881153+00:00
-- url     : https://prove2.me/submissions/c5d9995d-14db-4bf6-9690-133fb6f2acee

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_f8.hex_4f.Def_Besicovitch_SixPoint_RowColumnRescue
public import Theorems.hex_1c.hex_bf.Thm_Besicovitch_barC_mem_isolation_box
public import Theorems.hex_99.hex_9e.Thm_Besicovitch_barC_pos
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates


section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
private theorem rowUpper_eq_quadratic (c t₁ t₂ : ℝ) :
    rowUpper c t₁ t₂ =
      rowBase c + rowQuadratic1 * t₁ ^ 2 + rowQuadratic2 * t₂ ^ 2 -
        (9 / 2) * (c - 1) * t₁ - (9 / 2) * (c + 1) * t₂ := by
  simp only [rowUpper, rowBase, rowQuadratic1, rowQuadratic2]
  ring
private theorem norm_tangent {E : Type*} [SeminormedAddCommGroup E] (x : E) {r : ℝ}
    (hr : 0 < r) : ‖x‖ ≤ (‖x‖ ^ 2 + r ^ 2) / (2 * r) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * r)]
  nlinarith [sq_nonneg (‖x‖ - r)]
private theorem weighted_norm_tangent {E : Type*} [SeminormedAddCommGroup E]
    (x : E) (weight r k : ℝ) (hr : 0 < r) (hrelation : k = weight / (2 * r))
    (hweight : 0 ≤ weight) : weight * ‖x‖ ≤ k * (‖x‖ ^ 2 + r ^ 2) := by
  calc
    weight * ‖x‖ ≤ weight * ((‖x‖ ^ 2 + r ^ 2) / (2 * r)) :=
      mul_le_mul_of_nonneg_left (norm_tangent x hr) hweight
    _ = _ := by rw [hrelation]; ring
private theorem weighted_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a • x + b • y‖ ^ 2 =
      (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    real_inner_smul_left, real_inner_smul_right]
  ring
private theorem norm_sub_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e p w : E) :
    ‖e - p - w‖ ^ 2 = ‖e‖ ^ 2 + ‖p‖ ^ 2 + ‖w‖ ^ 2 - 2 * ⟪e, p⟫_ℝ -
      2 * ⟪e, w⟫_ℝ + 2 * ⟪p, w⟫_ℝ := by
  rw [show e - p - w = e - (p + w) by abel, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_add_right]
  ring
private theorem two_mul_norm_tangent {E : Type*} [SeminormedAddCommGroup E] (x : E) {r : ℝ}
    (hr : 0 < r) : 2 * ‖x‖ ≤ r + ‖x‖ ^ 2 / r := by
  have h := norm_tangent x hr
  calc
    2 * ‖x‖ ≤ 2 * ((‖x‖ ^ 2 + r ^ 2) / (2 * r)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = r + ‖x‖ ^ 2 / r := by field_simp; ring
private theorem quadratic_le_max_endpoints {a b d l x u : ℝ} (ha : 0 ≤ a)
    (hlx : l ≤ x) (hxu : x ≤ u) :
    a * x ^ 2 + b * x + d ≤ max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := by
  by_cases hlu : l = u
  · subst u
    have hx : x = l := le_antisymm hxu hlx
    subst x
    exact le_max_left _ _
  have hwidth : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hlx.trans hxu) hlu)
  have hleft : a * l ^ 2 + b * l + d ≤
      max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := le_max_left _ _
  have hright : a * u ^ 2 + b * u + d ≤
      max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := le_max_right _ _
  have hcurve : a * (x - l) * (x - u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha (sub_nonneg.mpr hlx))
      (sub_nonpos.mpr hxu)
  have hleftWeight : 0 ≤ u - x := sub_nonneg.mpr hxu
  have hrightWeight : 0 ≤ x - l := sub_nonneg.mpr hlx
  have hsecant :
      (u - l) * (a * x ^ 2 + b * x + d) ≤
        (u - x) * (a * l ^ 2 + b * l + d) +
          (x - l) * (a * u ^ 2 + b * u + d) := by
    nlinarith
  have hbound :
      (u - x) * (a * l ^ 2 + b * l + d) +
          (x - l) * (a * u ^ 2 + b * u + d) ≤
        (u - l) * max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := by
    nlinarith [mul_le_mul_of_nonneg_left hleft hleftWeight,
      mul_le_mul_of_nonneg_left hright hrightWeight]
  exact (mul_le_mul_iff_of_pos_left hwidth).mp (hsecant.trans hbound)
private theorem rowUpper_le_vertices {c t₁ t₂ : ℝ} (ht₁_one : t₁ ≤ 1)
    (ht₂_one : t₂ ≤ 1) (hsum : c ≤ t₁ + t₂) :
    rowUpper c t₁ t₂ ≤
      max (rowUpper c 1 1) (max (rowUpper c 1 (c - 1)) (rowUpper c (c - 1) 1)) := by
  have hquadratic1 : 0 ≤ rowQuadratic1 := by
    norm_num [rowQuadratic1, rowA1, rowA2, rowK, rowK1, rowK2, rowK3, rowRho1,
      rowRho2, rowRho3, rowSigma, rowEta]
  have hquadratic2 : 0 ≤ rowQuadratic2 := by
    norm_num [rowQuadratic2, rowA1, rowA2, rowK, rowK1, rowK2, rowK3, rowRho1,
      rowRho2, rowRho3, rowSigma, rowEta]
  have ht₁_lower : c - 1 ≤ t₁ := by linarith
  have ht₂_lower : c - 1 ≤ t₂ := by linarith
  have hsecond :
      rowUpper c t₁ t₂ ≤ max (rowUpper c t₁ (c - t₁)) (rowUpper c t₁ 1) := by
    have h := quadratic_le_max_endpoints hquadratic2
      (show c - t₁ ≤ t₂ by linarith) ht₂_one
        (b := -(9 / 2) * (c + 1))
        (d := rowBase c + rowQuadratic1 * t₁ ^ 2 - (9 / 2) * (c - 1) * t₁)
    rw [rowUpper_eq_quadratic, rowUpper_eq_quadratic, rowUpper_eq_quadratic]
    convert h using 1 <;> ring_nf
  have hdiagonal :
      rowUpper c t₁ (c - t₁) ≤
        max (rowUpper c (c - 1) 1) (rowUpper c 1 (c - 1)) := by
    have h := quadratic_le_max_endpoints (add_nonneg hquadratic1 hquadratic2)
      ht₁_lower ht₁_one
      (b := -2 * rowQuadratic2 * c - (9 / 2) * (c - 1) + (9 / 2) * (c + 1))
      (d := rowBase c + rowQuadratic2 * c ^ 2 - (9 / 2) * (c + 1) * c)
    rw [rowUpper_eq_quadratic, rowUpper_eq_quadratic, rowUpper_eq_quadratic]
    convert h using 1 <;> ring_nf
  have htop :
      rowUpper c t₁ 1 ≤ max (rowUpper c (c - 1) 1) (rowUpper c 1 1) := by
    have h := quadratic_le_max_endpoints hquadratic1 ht₁_lower ht₁_one
        (b := -(9 / 2) * (c - 1))
        (d := rowBase c + rowQuadratic2 - (9 / 2) * (c + 1))
    rw [rowUpper_eq_quadratic, rowUpper_eq_quadratic, rowUpper_eq_quadratic]
    convert h using 1 <;> ring_nf
  refine hsecond.trans (max_le ?_ ?_)
  · exact hdiagonal.trans <| max_le
      (le_max_right _ _ |>.trans <| le_max_right _ _)
      (le_max_left _ _ |>.trans <| le_max_right _ _)
  · exact htop.trans <| max_le
      (le_max_right _ _ |>.trans <| le_max_right _ _)
      (le_max_left _ _)
private theorem rowUpper_vertices_lt :
    max (rowUpper barC 1 1)
      (max (rowUpper barC 1 (barC - 1)) (rowUpper barC (barC - 1) 1)) <
        -8 / 25 := by
  rw [max_lt_iff, max_lt_iff]
  rcases barC_mem_isolation_box with ⟨hlower, hupper⟩
  constructor
  · norm_num [rowUpper, rowConstant, rowPositiveConstant, rowA1, rowA2, rowK,
      rowK1, rowK2, rowK3,
      rowRho1, rowRho2, rowRho3, rowSigma, rowEta] at hlower hupper ⊢
    nlinarith [sq_nonneg (barC - 13866128436518096 / 10 ^ 16)]
  · constructor
    · norm_num [rowUpper, rowConstant, rowPositiveConstant, rowA1, rowA2, rowK,
        rowK1, rowK2, rowK3,
        rowRho1, rowRho2, rowRho3, rowSigma, rowEta] at hlower hupper ⊢
      nlinarith [sq_nonneg (barC - 13866128436518096 / 10 ^ 16)]
    · norm_num [rowUpper, rowConstant, rowPositiveConstant, rowA1, rowA2, rowK,
        rowK1, rowK2, rowK3,
        rowRho1, rowRho2, rowRho3, rowSigma, rowEta] at hlower hupper ⊢
      nlinarith [sq_nonneg (barC - 13866128436518100 / 10 ^ 16)]
private theorem row_preconditioner_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p w₁ w₂ : E) (hp : ‖p‖ ≤ 1)
    (he : ‖e‖ = 1) (hseparation : barC ≤ ‖w₁ - w₂‖) :
    2 * ⟪p, rowK1 • w₁ + rowK2 • w₂ - rowK • e⟫_ℝ ≤ rowSigma +
      (rowK * (rowK1 * ‖w₁‖ ^ 2 + rowK2 * ‖w₂‖ ^ 2) -
        rowK1 * rowK2 * barC ^ 2 + rowK ^ 2 -
        2 * rowK * ⟪e, rowK1 • w₁ + rowK2 • w₂⟫_ℝ) / rowSigma := by
  let z := rowK1 • w₁ + rowK2 • w₂ - rowK • e
  have hk1 : 0 ≤ rowK1 := by norm_num [rowK1, rowRho1]
  have hk2 : 0 ≤ rowK2 := by norm_num [rowK2, rowRho2]
  have hK : 0 ≤ rowK := add_nonneg hk1 hk2
  have hseparation_sq : barC ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
    nlinarith [barC_pos, norm_nonneg (w₁ - w₂)]
  have hpz : 2 * ⟪p, z⟫_ℝ ≤ 2 * ‖z‖ := by
    have hinner := real_inner_le_norm p z
    nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_right hp (norm_nonneg z)]
  have hz_eq :
      ‖z‖ ^ 2 = rowK * (rowK1 * ‖w₁‖ ^ 2 + rowK2 * ‖w₂‖ ^ 2) -
        rowK1 * rowK2 * ‖w₁ - w₂‖ ^ 2 + rowK ^ 2 -
        2 * rowK * ⟪e, rowK1 • w₁ + rowK2 • w₂⟫_ℝ := by
    dsimp only [z]
    rw [norm_sub_sq_real, weighted_norm_sq w₁ w₂ hk1 hk2]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK, he,
      real_inner_smul_right]
    rw [real_inner_comm (rowK1 • w₁ + rowK2 • w₂) e]
    simp only [rowK]
    ring
  have hz_upper :
      ‖z‖ ^ 2 ≤ rowK * (rowK1 * ‖w₁‖ ^ 2 + rowK2 * ‖w₂‖ ^ 2) -
        rowK1 * rowK2 * barC ^ 2 + rowK ^ 2 -
        2 * rowK * ⟪e, rowK1 • w₁ + rowK2 • w₂⟫_ℝ := by
    have hproduct := mul_le_mul_of_nonneg_left hseparation_sq (mul_nonneg hk1 hk2)
    nlinarith
  have hsigma : 0 < rowSigma := by norm_num [rowSigma]
  have hpz_upper : 2 * ⟪p, z⟫_ℝ ≤ rowSigma + ‖z‖ ^ 2 / rowSigma :=
    hpz.trans (two_mul_norm_tangent z hsigma)
  have hz_scaled := (div_le_div_iff_of_pos_right hsigma).2 hz_upper
  dsimp only [z] at hpz_upper ⊢
  nlinarith
private theorem row_tangent_sq_expansion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p w₁ w₂ : E) (he : ‖e‖ = 1) :
    rowK1 * (‖e - p - w₁‖ ^ 2 + rowRho1 ^ 2) +
        rowK2 * (‖e - p - w₂‖ ^ 2 + rowRho2 ^ 2) +
          rowK3 * (‖e - w₁‖ ^ 2 + rowRho3 ^ 2) =
      rowK1 * (1 + rowRho1 ^ 2) + rowK2 * (1 + rowRho2 ^ 2) +
        rowK3 * (1 + rowRho3 ^ 2) + (rowK1 + rowK3) * ‖w₁‖ ^ 2 +
        rowK2 * ‖w₂‖ ^ 2 - 2 * ⟪e, (rowK1 + rowK3) • w₁ + rowK2 • w₂⟫_ℝ +
        rowK * ‖p‖ ^ 2 +
          2 * ⟪p, rowK1 • w₁ + rowK2 • w₂ - rowK • e⟫_ℝ := by
  rw [norm_sub_sub_sq e p w₁, norm_sub_sub_sq e p w₂, norm_sub_sq_real e w₁]
  simp only [he, one_pow, inner_sub_right, inner_add_right, real_inner_smul_right]
  rw [real_inner_comm p e]
  simp only [rowK]
  ring
private theorem row_tangent_sum_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p w₁ w₂ : E) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ 1)
    (hseparation : barC ≤ ‖w₁ - w₂‖) :
    10 * ‖e - p - w₁‖ + 10 * ‖e - p - w₂‖ + 9 * ‖e - w₁‖ ≤
      rowPositiveConstant barC + rowA1 * ‖w₁‖ ^ 2 + rowA2 * ‖w₂‖ ^ 2 -
        2 * ⟪e, rowA1 • w₁ + rowA2 • w₂⟫_ℝ := by
  have htangent1 := weighted_norm_tangent (e - p - w₁) 10 rowRho1 rowK1
    (by norm_num [rowRho1])
    (by norm_num [rowK1, rowRho1]) (by norm_num)
  have htangent2 := weighted_norm_tangent (e - p - w₂) 10 rowRho2 rowK2
    (by norm_num [rowRho2])
    (by norm_num [rowK2, rowRho2]) (by norm_num)
  have htangent3 := weighted_norm_tangent (e - w₁) 9 rowRho3 rowK3
    (by norm_num [rowRho3])
    (by norm_num [rowK3, rowRho3]) (by norm_num)
  have htangentSum :
      10 * ‖e - p - w₁‖ + 10 * ‖e - p - w₂‖ + 9 * ‖e - w₁‖ ≤
        rowK1 * (‖e - p - w₁‖ ^ 2 + rowRho1 ^ 2) +
          rowK2 * (‖e - p - w₂‖ ^ 2 + rowRho2 ^ 2) +
            rowK3 * (‖e - w₁‖ ^ 2 + rowRho3 ^ 2) := by linarith
  have hpz := row_preconditioner_inner_le e p w₁ w₂ hp he hseparation
  have hp_sq : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
  have hK : 0 ≤ rowK := by norm_num [rowK, rowK1, rowK2, rowRho1, rowRho2]
  have hkp : rowK * ‖p‖ ^ 2 ≤ rowK := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp_sq hK
  calc
    _ ≤ _ := htangentSum
    _ = _ := row_tangent_sq_expansion e p w₁ w₂ he
    _ ≤ rowK1 * (1 + rowRho1 ^ 2) + rowK2 * (1 + rowRho2 ^ 2) +
        rowK3 * (1 + rowRho3 ^ 2) + (rowK1 + rowK3) * ‖w₁‖ ^ 2 +
        rowK2 * ‖w₂‖ ^ 2 - 2 * ⟪e, (rowK1 + rowK3) • w₁ + rowK2 • w₂⟫_ℝ +
        rowK + (rowSigma +
          (rowK * (rowK1 * ‖w₁‖ ^ 2 + rowK2 * ‖w₂‖ ^ 2) -
            rowK1 * rowK2 * barC ^ 2 + rowK ^ 2 -
            2 * rowK * ⟪e, rowK1 • w₁ + rowK2 • w₂⟫_ℝ) / rowSigma) := by linarith
    _ = _ := by
      simp only [rowPositiveConstant, rowA1, rowA2, rowK, inner_add_right,
        real_inner_smul_right]
      ring
private theorem row_orientation_le_upper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e w₁ w₂ : E) (he : ‖e‖ = 1)
    (hseparation : barC ≤ ‖w₁ - w₂‖) :
    rowPositiveConstant barC + rowA1 * ‖w₁‖ ^ 2 + rowA2 * ‖w₂‖ ^ 2 -
        2 * ⟪e, rowA1 • w₁ + rowA2 • w₂⟫_ℝ ≤
      rowPositiveConstant barC + rowA1 * ‖w₁‖ ^ 2 + rowA2 * ‖w₂‖ ^ 2 +
        rowEta + ((rowA1 + rowA2) * (rowA1 * ‖w₁‖ ^ 2 + rowA2 * ‖w₂‖ ^ 2) -
          rowA1 * rowA2 * barC ^ 2) / rowEta := by
  have hk1 : 0 ≤ rowK1 := by norm_num [rowK1, rowRho1]
  have hk2 : 0 ≤ rowK2 := by norm_num [rowK2, rowRho2]
  have hk3 : 0 ≤ rowK3 := by norm_num [rowK3, rowRho3]
  have hK : 0 ≤ rowK := add_nonneg hk1 hk2
  have ha1 : 0 ≤ rowA1 := add_nonneg (add_nonneg hk1 hk3) <|
    div_nonneg (mul_nonneg hK hk1) (by norm_num [rowSigma])
  have ha2 : 0 ≤ rowA2 := add_nonneg hk2 <|
    div_nonneg (mul_nonneg hK hk2) (by norm_num [rowSigma])
  let u := rowA1 • w₁ + rowA2 • w₂
  have hseparation_sq : barC ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
    nlinarith [barC_pos, norm_nonneg (w₁ - w₂)]
  have hu_sq : ‖u‖ ^ 2 ≤
      (rowA1 + rowA2) * (rowA1 * ‖w₁‖ ^ 2 + rowA2 * ‖w₂‖ ^ 2) -
        rowA1 * rowA2 * barC ^ 2 := by
    rw [show ‖u‖ ^ 2 =
      (rowA1 + rowA2) * (rowA1 * ‖w₁‖ ^ 2 + rowA2 * ‖w₂‖ ^ 2) -
        rowA1 * rowA2 * ‖w₁ - w₂‖ ^ 2 by
      exact weighted_norm_sq w₁ w₂ ha1 ha2]
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_left hseparation_sq (mul_nonneg ha1 ha2)) _
  have horientation : -2 * ⟪e, u⟫_ℝ ≤ rowEta + ‖u‖ ^ 2 / rowEta := by
    have hinner := real_inner_le_norm (-e) u
    simp only [inner_neg_left, norm_neg, he, one_mul] at hinner
    calc
      -2 * ⟪e, u⟫_ℝ = 2 * (-⟪e, u⟫_ℝ) := by ring
      _ ≤ 2 * ‖u‖ := mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ ≤ rowEta + ‖u‖ ^ 2 / rowEta := two_mul_norm_tangent u (by norm_num [rowEta])
  have heta : 0 < rowEta := by norm_num [rowEta]
  have hu_scaled := (div_le_div_iff_of_pos_right heta).2 hu_sq
  dsimp only [u] at horientation hu_scaled
  nlinarith
private theorem rowWeighted_le_upper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p w₁ w₂ : E) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ 1)
    (hseparation : barC ≤ ‖w₁ - w₂‖) :
    10 * (‖e - p - w₁‖ + ‖e - p - w₂‖ - (4 * barC ^ 2 - 3 * barC + 2)) +
        9 * (‖e - w₁‖ - (barC - 1 +
          ((barC - 1) * (‖w₁‖ + barC) + (barC + 1) * ‖w₂‖) / 2)) ≤
      rowUpper barC ‖w₁‖ ‖w₂‖ := by
  have htangent := row_tangent_sum_le e p w₁ w₂ he hp hseparation
  have horientation := row_orientation_le_upper e w₁ w₂ he hseparation
  simp only [rowUpper, rowConstant] at ⊢
  linarith
private theorem rowWeighted_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e p w₁ w₂ : E) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1) (hseparation : barC ≤ ‖w₁ - w₂‖) :
    10 * (‖e - p - w₁‖ + ‖e - p - w₂‖ - (4 * barC ^ 2 - 3 * barC + 2)) +
        9 * (‖e - w₁‖ - (barC - 1 +
          ((barC - 1) * (‖w₁‖ + barC) + (barC + 1) * ‖w₂‖) / 2)) < 0 := by
  have hsum : barC ≤ ‖w₁‖ + ‖w₂‖ :=
    hseparation.trans (norm_sub_le w₁ w₂)
  have hupper := rowWeighted_le_upper e p w₁ w₂ he hp hseparation
  have hvertices := rowUpper_le_vertices hw₁ hw₂ hsum
  exact (hupper.trans hvertices).trans_lt (rowUpper_vertices_lt.trans (by norm_num))
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p w₁ w₂ : E) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ 1)
    (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1)
    (hseparation : barC ≤ ‖w₁ - w₂‖)
    (hrow : 4 * barC ^ 2 - 3 * barC + 2 ≤
      ‖e - p - w₁‖ + ‖e - p - w₂‖) :
    ‖e - w₁‖ < barC - 1 +
      ((barC - 1) * (‖w₁‖ + barC) + (barC + 1) * ‖w₂‖) / 2 := by
  have hweighted := rowWeighted_lt e p w₁ w₂ he hp hw₁ hw₂ hseparation
  by_contra hendpoint
  rw [not_lt] at hendpoint
  nlinarith
end Besicovitch
