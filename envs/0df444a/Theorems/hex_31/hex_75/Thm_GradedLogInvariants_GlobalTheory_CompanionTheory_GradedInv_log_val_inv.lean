-- Prove2me | Theorems.hex_31.hex_75.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_log_val_inv
-- name    : GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv.log_val_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:19.930624+00:00
-- url     : https://prove2.me/theorems/3175c617-6a65-5c73-b008-ffea61f56bd6
-- title:
--   Graded Inv: log val inv
-- statement:
--   The Graded Inv construction uses the log val inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LgOfSingleNegOneEqNeg.lean#L37-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LgOfSingleNegOneEqNeg.lean#L37-L59

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_2b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNeg
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GradedLogInvariants
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
open GradedLogInvariants.GlobalTheory GradedLogInvariants.GlobalTheory.CompanionTheory GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv.log_val_inv (D D' : Y.Dv) (hD : D' = -D) (y : AlgPt Y) (T : Y.Fnˣ) (hT : D.IsEqn (below y.1) T)
    {v : HeightOneSpectrum (𝓞 F)} (ε : TrueGeo.Ext v) :
    Real.log (ε.w (valAt y.1 ((T⁻¹ * (eqn D' (below y.1))⁻¹ : Y.Fnˣ) : Y.Fn))) =
      -Real.log (ε.w (valAt y.1 ((T * (eqn D (below y.1))⁻¹ : Y.Fnˣ) : Y.Fn))) +
        Real.log (ε.w (valAt y.1 (genAt D' (below y.1) * genAt D (below y.1)))) := by sorry
