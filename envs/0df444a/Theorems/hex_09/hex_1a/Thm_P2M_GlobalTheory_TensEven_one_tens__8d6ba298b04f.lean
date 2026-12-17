-- Prove2me | Theorems.hex_09.hex_1a.Thm_P2M_GlobalTheory_TensEven_one_tens__8d6ba298b04f
-- name    : P2M_GlobalTheory_TensEven_one_tens__8d6ba298b04f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:52:28.416639+00:00
-- url     : https://prove2.me/theorems/091a1a0e-f3c9-5607-8b07-edb4b7e0fc66
-- title:
--   P2 M Global Theory Tens Even one tens  8d6ba298b04f: P2 M Global Theory Tens Even one tens  8d6ba298b04f
-- statement:
--   The P2 M Global Theory Tens Even one tens  8d6ba298b04f construction uses the P2 M Global Theory Tens Even one tens  8d6ba298b04f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiIsEven.lean#L176-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiIsEven.lean#L176-L190

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensEven
open TopologicalSpace
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem P2M_GlobalTheory_TensEven_one_tens__8d6ba298b04f (T : Tens D D' W) (k : (Fin r × Fin r) × Fin 4) : eSec D'.P.A ≫ tensφ T.pr k = eSec D.P.A := by sorry

alias «GlobalTheory».«TensEven».«one_tensφ» := P2M_GlobalTheory_TensEven_one_tens__8d6ba298b04f
