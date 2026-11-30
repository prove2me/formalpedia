-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.stabilisers_trivial_of_adm17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:27:49.388772+00:00
-- url     : https://prove2.me/submissions/b59aec18-fb8b-42dc-aeae-0e3f10c64534

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_38.Thm_Formalism_UG_Final_InclInj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open IsDedekindDomain
open scoped TensorProduct
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (Lv : LevelData D) (u : D.what₂.Word) (h : Formalism.MainNotions.StandardLattice.adm17 D Lv)
    (hP : letI := D.host.cmStar; (Lv u).ProG) (hgk : StandardLattice.GBig D) : (D.mem u).C.StabZero := by
  letI := D.host.cmStar
  intro c
  have hbot := h hgk u hP c
  have h1 : ∀ γ : (D.mem u).C.stab 0 c,
      Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
        ((Lv u).stabI c γ : GL (Fin D.R.k) D.host.E) = 1 := by
    intro γ
    have hm : Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
        ((Lv u).stabI c γ : GL (Fin D.R.k) D.host.E) ∈
        Formalism.UG.ratPts D.sp.cm.sig D.sp.gram0 (FiniteAdeleRing (𝓞 D.host.F) D.host.F) ⊓
          (Lv u).U.map (MulAut.conj ((Lv u).y c : GL (Fin D.R.k) _)).toMonoidHom :=
      ⟨⟨((Lv u).stabI c γ : GL (Fin D.R.k) D.host.E), ((Lv u).stabI c γ).2, rfl⟩,
        ((Lv u).stabI_range c _ ((Lv u).stabI c γ).2).1 ⟨γ, rfl⟩⟩
    rw [hbot] at hm
    exact Subgroup.mem_bot.mp hm
  refine ⟨fun a b => (Lv u).stabI_inj c (Subtype.ext ?_)⟩
  exact Formalism.UG.Final.InclInj D.host.F D.host.E (Fin D.R.k)
    (FiniteAdeleRing (𝓞 D.host.F) D.host.F)
    (Formalism.UG.evalV D.host.F (Lv u).w1).toRingHom.domain_nontrivial ((h1 a).trans (h1 b).symm)
end Formalism.MainNotions.GlobalTheoryTheory
