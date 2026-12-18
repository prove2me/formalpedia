-- Prove2me | Theorems.hex_06.hex_9f.Thm_P2M_GlobalTheory_TwV_Xc_AwayId_lamC_zpow__a7d97be8bb2e
-- name    : P2M_GlobalTheory_TwV_Xc_AwayId_lamC_zpow__a7d97be8bb2e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:04:02.341415+00:00
-- url     : https://prove2.me/theorems/069f73fc-7690-5322-a873-4114d74bd665
-- title:
--   P2 M Global Theory Tw V Xc Away Id lam C zpow  a7d97be8bb2e: P2 M Global Theory Tw V Xc Away Id lam C zpow  a7d97be8bb2e
-- statement:
--   The P2 M Global Theory Tw V Xc Away Id lam C zpow  a7d97be8bb2e construction uses the P2 M Global Theory Tw V Xc Away Id lam C zpow  a7d97be8bb2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteScalarsAgreeAwayFromPlace.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteScalarsAgreeAwayFromPlace.lean#L36-L39

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_9c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiAlgUnitInert
import Definitions.hex_e7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GidxFacts
import Definitions.hex_ce.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetLatticeTuplesAgreeingAwayFromPlaceStatement
import Definitions.hex_db.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeDetIdealCharacterEqConstMulDetStatement
import Definitions.hex_51.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsAgreeAwayOfLatticeTuplesAgreeAwayStatement
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement
import Definitions.hex_af.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReaderLevelBadPrimesCoprimeResidueCharStatement
import Definitions.hex_bb.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePointDetNormOneOrderEqNegLengthStatement
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteScalarsAgreeAwayFromPlace
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.AwayId

theorem P2M_GlobalTheory_TwV_Xc_AwayId_lamC_zpow__a7d97be8bb2e {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {x : ℂ} (hx : x ∈ TaylorLogMetric.Qbar) (n : ℤ) :
    TaylorLogMetric.lamC lam (x ^ n) = TaylorLogMetric.lamC lam x ^ n := by sorry

alias «GlobalTheory».«TwV».«Xc».«AwayId».«lamC_zpow'» := P2M_GlobalTheory_TwV_Xc_AwayId_lamC_zpow__a7d97be8bb2e
