-- Prove2me | solution 1 for AesGcmDebianAll.tablesOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:48:44.858586+00:00
-- url     : https://prove2.me/submissions/d5a4a72e-bffc-4ba5-b40d-694ba06b646e

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
open AesGcmDebianAll Arm64.Obj


theorem solution : TablesOk := by
  intro pl
  have hs : (opensslDebianAesGcmAllLib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).isSome = true := by decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
  have hrel : (opensslDebianAesGcmAllLib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).map (·.relocs) = some
    (tableFns.zipIdx.map fun (n, i) => ({ off := 8 * i, kind := .abs64, sym := n } : RelocEntry)) := by
    decide +kernel
  have hz : (opensslDebianAesGcmAllLib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).map (·.zeroTail) = some 0 := by decide +kernel
  have hb : (opensslDebianAesGcmAllLib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).map (·.bytes) = some (List.replicate 96 0#8) := by decide +kernel
  rw [hd] at hrel hz hb
  simp only [Option.map_some, Option.some.injEq] at hrel hz hb
  have hl' : tableFns.all (fun n => (Arm64.Obj.lookup n opensslDebianAesGcmAllLib.text.symbols).isSome) = true := by
    decide +kernel
  have hres : ∀ n ∈ tableFns, opensslDebianAesGcmAllLib.text.resolve pl n = opensslDebianAesGcmAllLib.fnAddr pl n := by
    intro n hn
    have h := List.all_eq_true.mp hl' n hn
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
    simp [Arm64.Obj.CodeBlock.resolve, Arm64.Obj.PlacedLib.fnAddr, hk]
  simp only [hd, Option.map_some]
  congr 1
  unfold Arm64.Obj.PlacedLib.patchedData
  rw [hrel, hz, hb]
  simp only [tableFns, List.zipIdx, List.map, List.foldl, Arm64.Obj.PlacedLib.patchDataReloc]
  repeat rw [hres _ (by simp [tableFns])]
  simp [Arm64.Obj.addSignedAddr, Arm64.Obj.bytesLE, AesGcmDebian.leBytes, tableFns, List.range_succ, List.take_append]
