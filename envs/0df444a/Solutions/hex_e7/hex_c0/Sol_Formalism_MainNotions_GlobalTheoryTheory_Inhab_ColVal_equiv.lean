-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.ColVal_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:22:31.524261+00:00
-- url     : https://prove2.me/submissions/efe56191-93e1-4fbc-9711-8184399b817e

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution {D : D7} {u : D.what₂.Word} (CV : ColVal D u) :
    Nonempty (((D.fm u).lat 0).V ≃ₗ[D.what₂.LL]
      (∀ _ : (D.mem u).C.cls 0, ↥(TSpan D.what₂.LL ((D.fm u).lam 0)))) := by
  let f : ((D.fm u).lat 0).V →ₗ[D.what₂.LL]
      (∀ _ : (D.mem u).C.cls 0, ↥(TSpan D.what₂.LL ((D.fm u).lam 0))) :=
    LinearMap.pi fun c => LinearMap.codRestrict (TSpan D.what₂.LL ((D.fm u).lam 0))
      ((LinearMap.proj c).comp CV.co) (fun x => (CV.co_range (CV.co x)).mp ⟨x, rfl⟩ c)
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y hxy => CV.co_inj ?_, fun g => ?_⟩⟩
  · funext c
    exact congrArg Subtype.val (congrFun hxy c)
  · obtain ⟨x, hx⟩ := (CV.co_range (fun c => (g c : MvPolynomial _ D.what₂.LL))).mpr (fun c => (g c).2)
    refine ⟨x, ?_⟩
    funext c
    exact Subtype.ext (congrFun hx c)
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
