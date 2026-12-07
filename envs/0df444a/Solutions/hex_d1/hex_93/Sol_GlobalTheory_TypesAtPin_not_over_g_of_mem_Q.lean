-- Prove2me | solution 1 for GlobalTheory.TypesAtPin.not_over_g_of_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:38.775485+00:00
-- url     : https://prove2.me/submissions/0ee0b8b8-26bd-4dcc-ad6a-1722df05a701

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNeAlt
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockCharIntegral
import Definitions.hex_3d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuIntOfCharTied
import Definitions.hex_e5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnrAtOfMulLeft
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_97.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameRamifiedTypeAtPlaceStatement
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameBlockTypeAtSplitPlaceStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProductStatement
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockTypeVectorIrreducibleSplitsAsProductStatement
import Definitions.hex_ce.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm4OfRowsA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TypesAtPin
namespace GlobalTheory.TypesAtPin
theorem _root_.solution (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ D.nd.Q i)
    (k : Fin 2) : w ∉ placesOver D.host.E (D.host.g k) := by
  intro hk
  have hS : w ∈ D.nd.S i := (D.nd.S_def i w).2 ⟨by
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk), D.nd.SQ_l i w (Or.inr hw)⟩
  exact Finset.disjoint_left.1 (D.nd.SQ_disj i) hS hw
end GlobalTheory.TypesAtPin
