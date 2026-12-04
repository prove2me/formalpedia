-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diamond_isometry_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:51.809795+00:00
-- url     : https://prove2.me/submissions/9f0ba7fc-2adf-438b-9f48-49038fc1abd8

import Definitions.hex_fb.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_MetricDisjointSupportOrthogonal
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_ee.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PolynomialFunctionFrameTranslate
import Theorems.hex_69.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_majorant_norm_diamond_invariant
import Theorems.hex_59.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_isSesq_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hC : ChiFin0 Tf) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) : DiamondIsometry D u := by
  intro v w a x y
  have hv : InfinitePlace.mk v.embedding = v := InfinitePlace.mk_embedding v
  have hF := isSesq_comp (isSesq_maj ((D.fm u).lat 0).b ((D.fm u).lat 0).X) (t2sRv w a) v
  have hG := isSesq_maj ((D.fm u).lat 0).b ((D.fm u).lat 0).X v
  refine sesq_ext (F := fun x y => majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v (t2sRv w a x) (t2sRv w a y))
    (G := majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v) (σ := v.embedding) (exists_im_ne_zero v) hF hG (fun z => ?_) x y
  show majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v (t2sRv w a z) (t2sRv w a z) =
    majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v z z
  have h := majorant_norm_diamond_invariant Tf hC hS w a z v.embedding
  rw [hv] at h
  rw [majAt_self, majAt_self] at h ⊢
  rw [Complex.ofReal_re, Complex.ofReal_re] at h
  rw [h]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
