-- Prove2me | Theorems.hex_14.hex_71.Thm_Formalism_IndefR_NX_splitEmbOn_emb
-- name    : Formalism.IndefR.NX.splitEmbOn_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:29:22.933616+00:00
-- url     : https://prove2.me/theorems/14713778-b710-5a54-b5b8-2bf1fbba638f
-- title:
--   NX: split Emb On emb
-- statement:
--   The NX construction uses the split Emb On emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L414-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L414-L417

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)}

theorem Formalism.IndefR.NX.splitEmbOn_emb (V : HSp D) (K : Set (GA D V)) (T : Set (HeightOneSpectrum (𝓞 D.host.F)))
    (s : ∀ v ∈ T, SplitD D v) (hK : ∀ v (hv : v ∈ T), ∀ a ∈ Kv v V.rank, embV V (s v hv) a ∈ K)
    (h1 : (1 : GA D V) ∈ K) {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ T) :
    (splitEmbOn V K T s hK h1).emb v = embV V (s v hv) := by sorry
