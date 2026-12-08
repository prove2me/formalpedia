-- Prove2me | Theorems.hex_17.hex_f3.Thm_GlobalTheory_Published_SiegelSectionIwasawa_cartan_sum
-- name    : GlobalTheory.Published.SiegelSectionIwasawa.cartan_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:44:16.871494+00:00
-- url     : https://prove2.me/theorems/17f36d82-8583-53ec-8dc4-1d4f60b6bd6c
-- title:
--   Siegel Section Iwasawa: cartan sum
-- statement:
--   The Siegel Section Iwasawa construction uses the cartan sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelSectionLeviMulEqAbsDetPow.lean#L90-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelSectionLeviMulEqAbsDetPow.lean#L90-L126

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelSectionIwasawa
variable {D : D7}
variable {m k r : ℕ} {X Y : Matrix (Fin m) (Fin r) ℂ} {Z : Matrix (Fin m) (Fin k) ℂ} {P R : Matrix (Fin r) (Fin m) ℂ}
  {Q : Matrix (Fin k) (Fin m) ℂ} {G : Matrix (Fin m) (Fin m) ℂ} {G₀ s₀ B B' : Matrix (Fin k) (Fin k) ℂ}

theorem GlobalTheory.Published.SiegelSectionIwasawa.cartan_sum (PX : P * X = 1) (PZ : P * Z = 0) (PY : P * Y = 0) (QX : Q * X = 0) (QZ : Q * Z = 1) (QY : Q * Y = 0)
    (RX : R * X = 0) (RZ : R * Z = 0) (RY : R * Y = 1) (hs : X * P + Z * Q + Y * R = 1)
    (hG : G = Rᴴ * P + Qᴴ * (G₀ * Q) + Pᴴ * R) (h₀ : IsCartanInv G₀ s₀) (hB : G₀ * s₀ = Bᴴ * B) (hB' : B' * B = 1) :
    IsCartanInv G (X * R + Z * (s₀ * Q) + Y * P) ∧
      G * (X * R + Z * (s₀ * Q) + Y * P) = Pᴴ * P + Qᴴ * (Bᴴ * B * Q) + Rᴴ * R := by sorry
