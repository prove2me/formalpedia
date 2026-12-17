-- Prove2me | Theorems.hex_40.hex_e4.Thm_UpperTheory_embedding_bijective_multiplicity
-- name    : UpperTheory.embedding_bijective_multiplicity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:22.275818+00:00
-- url     : https://prove2.me/theorems/40e4b581-7c79-5f4e-bcfb-3d50f8e306ba
-- title:
--   Upper Theory: embedding bijective multiplicity
-- statement:
--   The Upper Theory construction uses the embedding bijective multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EmbeddingBijectiveMultiplicity.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EmbeddingBijectiveMultiplicity.lean#L10-L50

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_da.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCmHostRootNeSelf
import Definitions.hex_20.hex_04.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingBijectiveMultiplicity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder

theorem UpperTheory.embedding_bijective_multiplicity :
    ∀ (D : D7) (O : Setup D), Function.Bijective (fun a : D.what₂.Tau × Bool => (cond a.2 (DV.tauEmb D a.1) (conjEmb (DV.tauEmb D a.1)) : D.host.E →+* ℂ)) ∧ ∀ a : D.what₂.Tau × Bool, O.S.Dw.mult (cond a.2 (DV.tauEmb D a.1) (conjEmb (DV.tauEmb D a.1))) = rkB D.what₂.Tau O.N O.j a := by sorry
