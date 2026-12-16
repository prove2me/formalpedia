-- Prove2me | solution 1 for GlobalTheory.PolArc.jK_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:33:00.817479+00:00
-- url     : https://prove2.me/submissions/20898e70-18c0-475d-bd35-346a6ab160b1

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_a8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBaseStatement
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcComparisonStatement
import Definitions.hex_22.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcSectionStatement
import Definitions.hex_ac.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcFrameStatement
import Definitions.hex_1e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcValuationStatement
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolArc
namespace GlobalTheory.PolArc
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (z : Sp (FractionRing R)) : (Out.jK R z).asIdeal = ⊥ := by
  have hz : z.asIdeal = ⊥ := by haveI := z.isPrime; exact Ideal.eq_bot_of_prime _
  change Ideal.comap (algebraMap R (FractionRing R)) z.asIdeal = ⊥
  rw [hz]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R _)
end GlobalTheory.PolArc
