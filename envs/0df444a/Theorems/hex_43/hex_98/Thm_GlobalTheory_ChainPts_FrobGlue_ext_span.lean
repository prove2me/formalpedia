-- Prove2me | Theorems.hex_43.hex_98.Thm_GlobalTheory_ChainPts_FrobGlue_ext_span
-- name    : GlobalTheory.ChainPts.FrobGlue.ext_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:45:02.490483+00:00
-- url     : https://prove2.me/theorems/43985977-9e62-5ae1-bdde-b091247a0233
-- title:
--   Frob Glue: ext span
-- statement:
--   The Frob Glue construction uses the ext span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveMapsGlueAffineCover.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveMapsGlueAffineCover.lean#L27-L37

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_14.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobLinSig
import Definitions.hex_f6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfBasis
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCover
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.FrobGlue

theorem GlobalTheory.ChainPts.FrobGlue.ext_span {A A' M N P : Type} [CommRing A] [CommRing A'] [AddCommGroup M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A' P] (τ : M →+ N) (hτ : Submodule.span A (Set.range τ) = ⊤) (r : A → A') (f g : N → P)
    (f0 : ∀ x y, f (x + y) = f x + f y) (g0 : ∀ x y, g (x + y) = g x + g y)
    (f1 : ∀ (a : A) x, f (a • x) = r a • f x) (g1 : ∀ (a : A) x, g (a • x) = r a • g x)
    (h : ∀ x, f (τ x) = g (τ x)) (y : N) : f y = g y := by sorry
