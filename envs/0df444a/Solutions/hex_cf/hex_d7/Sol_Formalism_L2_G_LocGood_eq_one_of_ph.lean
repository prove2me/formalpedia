-- Prove2me | solution 1 for Formalism.L2.G.LocGood.eq_one_of_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:37:37.163914+00:00
-- url     : https://prove2.me/submissions/add5ef0c-be15-4b95-8a9e-c500db0924bd

import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Theorems.hex_67.hex_6f.Thm_Formalism_L2_G_LocGood_uGL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
open Formalism.L2.G.LocGood
variable {A : LocAt F E n G} (H : LocGood σ J A)
include H
namespace Formalism.L2.G.LocGood
theorem _root_.solution (v : Fin G.P.nV) (x : GL (Fin n) (E ⊗[F] (A.pl v).1.adicCompletion F))
    (hx : x ∈ UPts σ J ((A.pl v).1.adicCompletion F)) (h1 : bc (A.ph v) x = 1) : x = 1 := by
  have h2 : H.uGL v ⟨x, hx⟩ = 1 := by rw [H.uGL_apply]; exact h1
  have h3 : (⟨x, hx⟩ : UPts σ J ((A.pl v).1.adicCompletion F)) = 1 := (MulEquiv.map_eq_one_iff _).1 h2
  exact congrArg Subtype.val h3
end Formalism.L2.G.LocGood
