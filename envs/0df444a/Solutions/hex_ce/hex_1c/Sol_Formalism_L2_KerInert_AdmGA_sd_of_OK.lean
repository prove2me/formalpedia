-- Prove2me | solution 1 for Formalism.L2.KerInert.AdmGA.sd_of_OK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:32:58.296149+00:00
-- url     : https://prove2.me/submissions/6bfc9fcb-620f-4605-903f-c736eba2d5e5

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
import Theorems.hex_c6.hex_f6.Thm_Formalism_L2_KerInert_RepRec_isSD_core
import Theorems.hex_60.hex_56.Thm_Formalism_L2_KerInert_RepRec_isSD_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmGA
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E]
namespace Formalism.L2.KerInert.AdmGA
theorem _root_.solution (sp : Spaces R F E) {N n : ℕ} (h : N = n) {J : Matrix (Fin N) (Fin N) E} {a : 𝓞 E}
    {Lb : Submodule (𝓞 E) (Fin N → E)} {y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)} (hok : OK sp J a Lb y)
    (g : (Fin N → E) ≃ₗ[E] (Fin N → E)) (dt : (E ⊗[F] FiniteAdeleRing (𝓞 F) F)ˣ) :
    Even n ∧ IsSDLat E n (Formalism.L2.PairingIndexBounds.F.PtD.re (F := F) h
      (Formalism.L2.PairingIndexBounds.F.toStd (sp.cm.sig : E →+* E) J
        (Formalism.L2.PairingIndexBounds.F.compan (sp := sp) J a (Formalism.L2.PairingIndexBounds.F.latAd y Lb))) g dt).N := by
  obtain ⟨hev, hco, hJ, hLb, hM0, hsd, hy⟩ := hok
  exact ⟨h ▸ hev, Formalism.L2.KerInert.RepRec.isSD_re h
    (Formalism.L2.KerInert.RepRec.isSD_core (sp := sp) J hJ hco y hy hLb a rfl hM0 hsd) g dt⟩
end Formalism.L2.KerInert.AdmGA
