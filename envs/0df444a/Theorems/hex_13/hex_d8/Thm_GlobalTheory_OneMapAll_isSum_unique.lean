-- Prove2me | Theorems.hex_13.hex_d8.Thm_GlobalTheory_OneMapAll_isSum_unique
-- name    : GlobalTheory.OneMapAll.isSum_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:20:09.241602+00:00
-- url     : https://prove2.me/theorems/13d8ed72-40d7-52fe-b899-4f17d11a3bf2
-- title:
--   One Map All: is Sum unique
-- statement:
--   The One Map All construction uses the is Sum unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapOfOfExtends.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapOfOfExtends.lean#L96-L103

import Mathlib
import Definitions.hex_49.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinsMerge
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapAll
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.L2.DIV GlobalTheory.FieldBC Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.MainNotions Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {C : Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m}
variable {Tp : Type} {tup : Tp → T0}

theorem GlobalTheory.OneMapAll.isSum_unique {O : OMDat C R i Tp tup} {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ ι x₀} (h : O.Pins κ v₀ ι x₀) (t : Tp)
    {x : O.Cl' t → VsV D i O.c'.F} {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f f' : Rul (C.Q.Xo ((i : ℕ) + 1)) O.c'}
    (hf : f ∈ sec _ O.c' a n) (hf' : f' ∈ sec _ O.c' a n) (h1 : IsSum O t x f) (h2 : IsSum O t x f') : f = f' := by sorry
