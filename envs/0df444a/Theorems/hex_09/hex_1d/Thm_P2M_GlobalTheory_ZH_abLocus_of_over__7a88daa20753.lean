-- Prove2me | Theorems.hex_09.hex_1d.Thm_P2M_GlobalTheory_ZH_abLocus_of_over__7a88daa20753
-- name    : P2M_GlobalTheory_ZH_abLocus_of_over__7a88daa20753
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:41:49.340279+00:00
-- url     : https://prove2.me/theorems/091d0b8f-18e4-5e44-8612-0b2075c44fcd
-- title:
--   P2 M Global Theory ZH ab Locus of over  7a88daa20753: P2 M Global Theory ZH ab Locus of over  7a88daa20753
-- statement:
--   The P2 M Global Theory ZH ab Locus of over  7a88daa20753 construction uses the P2 M Global Theory ZH ab Locus of over  7a88daa20753 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianExtensionAbelianOverOpenPart.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianExtensionAbelianOverOpenPart.lean#L13-L35

import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
import Definitions.hex_e9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianExtensionAbelianOverOpenPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.ZH

theorem P2M_GlobalTheory_ZH_abLocus_of_over__7a88daa20753 : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (FinalForm : ZHOut ρ M U₀ EE), S.Over₀ M U₀ → (U₀ : Set M.Z) ⊆ abLocus FinalForm.G := by sorry

alias «GlobalTheory».«ZH».«abLocus_of_over₀» := P2M_GlobalTheory_ZH_abLocus_of_over__7a88daa20753
