-- Prove2me | Theorems.hex_34.hex_bc.Thm_GlobalTheory_TwV_EntrySupportBounds_cosetNonempty
-- name    : GlobalTheory.TwV.EntrySupportBounds.cosetNonempty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:41:54.207517+00:00
-- url     : https://prove2.me/theorems/34bc0c78-c55f-5a82-b19f-5d1ed0a0e865
-- title:
--   Entry Support Bounds: coset Nonempty
-- statement:
--   The Entry Support Bounds construction uses the coset Nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChain.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChain.lean#L93-L96

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwChainWtSharpDivDe
import Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastColumnStepDatumEqTwistTopDatum
import Definitions.hex_96.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFramesStatement
import Definitions.hex_e5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorSameCouplingCosetAllBadPrimesStatement
import Definitions.hex_02.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepresentativeBoundedAtBadPrimesStatement
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChain
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.EntrySupportBounds
open GlobalTheory.Mem.Col2 GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwV.EntrySupportBounds.cosetNonempty {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
    (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {n : ℕ} (fr : rowSG Pr sel mu → (Sp X.E n ≃ₗ[X.E] Sp X.E n))
    (y0 : rowSG Pr sel mu → Sp X.E n) : ∃ y : Sp X.E n, ∀ P, SameCoset sel mu cst P ((fr P).symm y) (y0 P) := by sorry
