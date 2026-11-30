-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.Le_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:12.844443+00:00
-- url     : https://prove2.me/submissions/210c5e01-0284-4905-b249-13b27bad9a4c

import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
import Definitions.hex_64.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPb
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Theorems.hex_b8.hex_bd.Thm_Formalism_MainNotions_G_LatticeSystems_je_LeAt_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (e : Edge W Qq (0 + 1)) (he : IsEdge p n' 1 e) (s : ℕ) :
    IsLattice O (LeAt p ι σ w s e) :=
  LatticeSystems.je_LeAt_lat (gat1 h) (0 : Fin 1) s e he
end Formalism.MainNotions.G.Inhab
