-- Prove2me | Theorems.hex_1d.hex_ad.Thm_GlobalTheory_HilbertThetaSeries_LatBasis_exists_root
-- name    : GlobalTheory.HilbertThetaSeries.LatBasis.exists_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:52:46.163495+00:00
-- url     : https://prove2.me/theorems/1dad7eab-57b5-5533-b985-7138c8732487
-- title:
--   Lat Basis: exists root
-- statement:
--   The Lat Basis construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L78-L91

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_bd.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsRealMatrixForLatticeAndDualWithDet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_46.hex_a5.Thm_GlobalTheory_InertResidue_exists_root
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_IntDiv_exists_root
import Theorems.hex_71.hex_4c.Thm_GlobalTheory_IntegralJets_exists_root
import Theorems.hex_bf.hex_c7.Thm_GlobalTheory_MemLoc_FrobLaws_exists_root
import Theorems.hex_3c.hex_a6.Thm_GlobalTheory_MovedSplit_exists_root
import Theorems.hex_0b.hex_c6.Thm_GlobalTheory_NonPowerRoot_exists_root
import Theorems.hex_81.hex_e1.Thm_GlobalTheory_ResidueRoot_exists_root
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_ShortMove_exists_root
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_SplitIdem_exists_root
import Theorems.hex_ab.hex_51.Thm_GlobalTheory_SplitPlace_exists_root
import Theorems.hex_6d.hex_30.Thm_GlobalTheory_TameKummer_exists_root
import Theorems.hex_53.hex_6e.Thm_GlobalTheory_ThetaEquiv_exists_root
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TorsCoord_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_9c.hex_42.Thm_GlobalTheory_VacuumCharacter_exists_root
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LatBasis

theorem GlobalTheory.HilbertThetaSeries.LatBasis.exists_root {κ : Type} [Fintype κ] [DecidableEq κ] (G : Matrix κ κ ℝ) (h : G.PosDef) :
    ∃ R : Matrix κ κ ℝ, Rᵀ * R = G := by sorry
