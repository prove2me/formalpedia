-- Prove2me | solution 1 for GlobalTheory.NPin.isobaricRigid_of_pin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:53.711887+00:00
-- url     : https://prove2.me/submissions/bd8f05aa-2c1a-4dfb-9ce1-ce2de45dd7f4

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_58.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricRigidOfPin
import Theorems.hex_d1.hex_b2.Thm_GlobalTheory_HeightCounting_Blocks_readsCusp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_RowPar_isobaricRigid_of_jacquetShalika


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NPin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField
  IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.NPin
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → GlobalTheory.Published.JacquetShalika →
    ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), IsobaricRigid D.nd D.naut := by
  intro hF hJ hL D P
  have := GlobalTheory.CuspRep.host_isCMField D.host
  exact GlobalTheory.RowPar.isobaricRigid_of_jacquetShalika hJ.1 (GlobalTheory.HeightCounting.Blocks.readsCusp hF P.cg)
end GlobalTheory.NPin
