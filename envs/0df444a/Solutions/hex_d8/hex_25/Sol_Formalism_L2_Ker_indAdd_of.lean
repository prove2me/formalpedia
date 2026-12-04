-- Prove2me | solution 1 for Formalism.L2.Ker.indAdd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:47:30.966576+00:00
-- url     : https://prove2.me/submissions/c5d469ea-1198-4fac-9f2f-06c72391adb2

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_43.hex_11.Thm_Formalism_L2_Ker_ad_xiL_sum
import Theorems.hex_f8.hex_41.Thm_Formalism_L2_Ker_ad_onV_sum
import Theorems.hex_c0.hex_d4.Thm_Formalism_L2_Ker_ad_cosInd_sum
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution (hD : 0 < D) (hfin : LatFin (X := X) a b Sall) (hT : A.IndTieD a b Sall D) : A.IndAdd a b Sall D := by
  intro N N' c c' x hc hc' hR z
  have := hfin N N' c c' hR.1 hR.2.1 hc hc'
  let _ := Fintype.ofFinite (↥(mulLat c (homAt Sall N N')) ⧸ (mulLat (c * c') (homAt Sall N N')).comap (mulLat c (homAt Sall N N')).subtype)
  have hRc : InRange Sall D c N N' x := ⟨hR.1, hR.2.1, hc, (Dvd.intro _ rfl).trans hR.2.2.2.1, hR.2.2.2.2⟩
  unfold latSum
  rw [finsum_eq_sum_of_fintype, hT N N' c x hRc hD z]
  have h1 : ∀ q : ↥(mulLat c (homAt Sall N N')) ⧸ (mulLat (c * c') (homAt Sall N N')).comap (mulLat c (homAt Sall N N')).subtype,
      InRange Sall D (c * c') N N' (x + ((Function.surjInv (Submodule.Quotient.mk_surjective
        ((mulLat (c * c') (homAt Sall N N')).comap (mulLat c (homAt Sall N N')).subtype)) q : ↥(mulLat c (homAt Sall N N'))) : HomE X.E a b)) :=
    fun q => hR.add (Subtype.coe_prop _)
  rw [Finset.sum_congr rfl fun q _ => hT N N' (c * c') _ (h1 q) hD z, ← Finset.mul_sum]
  congr 1
  unfold xiC xiV
  rw [← ad_xiL_sum]
  congr 1
  funext v
  rw [← ad_onV_sum]
  congr 1
  funext t
  exact ad_cosInd_sum Sall N N' c c' x t
end Formalism.L2.Ker
