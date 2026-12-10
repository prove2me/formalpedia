-- Prove2me | solution 1 for Formalism.L2.Ker.lamQB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:45:42.673164+00:00
-- url     : https://prove2.me/submissions/400c5cdd-162c-4b05-ab59-267cd078986b

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_eb.hex_86.Thm_Formalism_L2_Ker_glint_int
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Ker_unitV_eq
import Theorems.hex_cf.hex_fe.Thm_Formalism_L2_Ker_det_castQ
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_da.hex_f8.Thm_Formalism_L2_Col_ciAtN_inX
import Theorems.hex_14.hex_52.Thm_Formalism_L2_Col_ciEN
import Theorems.hex_04.hex_0c.Thm_Formalism_L2_Col_redP_det
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {kj r n c d : ℕ} (hkj : kj = r) (hn : n = r + d) {g : Sp E n ≃ₗ[E] Sp E n}
    (hg : g ∈ GLint E n P) {rr : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hrg : ∀ x, rr (Loc.inX E n c x) = Loc.inX E n c (g x)) :
    LocE.lamQB ξ kj n rr.toLinearMap = (xiZ ξ ((redMQ P g.toLinearMap).submatrix (brI hn) (brI hn)).det)⁻¹ := by
  subst hkj
  subst hn
  have hd : kj + d - kj = d := by omega
  have e0 := det_castQ hd (fun s t => Loc.atN (rr.toLinearMap (Loc.eN E (kj + d + c) (kj + t))) (kj + s))
  have hm : (Matrix.of fun s t : Fin d => Loc.atN (rr.toLinearMap (Loc.eN E (kj + d + c) (kj + t.1))) (kj + s.1)) =
      Matrix.of fun s t : Fin d => g.toLinearMap (Pi.single (brI rfl t) 1) (brI rfl s) := by
    ext s t
    have ht : kj + t.1 < kj + d := by have := t.2; omega
    have hs : kj + s.1 < kj + d := by have := s.2; omega
    show Loc.atN (rr (Loc.eN E (kj + d + c) (kj + t.1))) (kj + s.1) = _
    rw [ciEN ht, hrg, ciAtN_inX hs]
    rfl
  have e1 : redP P (Matrix.of fun s t : Fin (kj + d - kj) => Loc.atN (rr.toLinearMap (Loc.eN E (kj + d + c) (kj + t.1))) (kj + s.1)).det =
      ((redMQ P g.toLinearMap).submatrix (brI rfl) (brI rfl)).det := by
    rw [e0, hm, redP_det (Matrix.of fun s t : Fin d => g.toLinearMap (Pi.single (brI rfl t) 1) (brI rfl s)) fun s t => glint_int P hg _ _]
    exact congrArg Matrix.det (Matrix.ext fun _ _ => rfl)
  unfold LocE.lamQB
  rw [unitV_eq]
  exact congrArg (fun z => (xiZ ξ z)⁻¹) e1
end Formalism.L2.Ker
