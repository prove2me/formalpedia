-- Prove2me | Theorems.hex_10.hex_d0.Thm_AesGcmDebianAll_allCpuOk
-- name    : AesGcmDebianAll.allCpuOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:26:24.161869+00:00
-- url     : https://prove2.me/theorems/10d0a2dd-b377-558c-9401-216099885baa
-- title:
--   Debian OpenSSL's AArch64 AES-GCM on every CPU — start-up sets the capability word; on every CPU with FP and Advanced SIMD, the provider table a sound word picks computes GCM-AE and GCM-AD
-- statement:
--   `AllCpuOk` (bundle `AesGcmDebianAll_Spec`), four conjuncts about Debian's AArch64 object code of OpenSSL 3.5.9 (`opensslDebianAesGcmAllLib`, eleven objects of `libcrypto.a`), on the semantics with CPU features (`Arm64.V2.isa`), each contract with every byte its precondition owns or reads below $2^{48}$:
--   - **Start-up** (`StartupOk`): `OPENSSL_cpuid_setup`, from the load image, sets `OPENSSL_armcap_P` to `capOf cpu` (computed from `AT_HWCAP`, `AT_HWCAP2` and, when `HWCAP_CPUID` is reported, `MIDR_EL1`) when `OPENSSL_armcap` is unset, and to the low 32 bits of the value `strtoul` returns for the variable's string when it is set; called again it changes nothing. This holds on every CPU, for every environment a process can have (`Glibc.EnvironOk`), every locale and every `errno` address, with hooks meeting glibc's contracts of `getauxval`, `getenv` and `strtoul` (the value is glibc's parse of the string, and `errno` is what that call leaves).
--   - **The tables** (`TablesOk`): for every placement, the data object `.data.rel.ro` of `cipher_aes_gcm_hw.o` holds the two provider tables, the addresses of `armv8_aes_gcm_initkey`, `ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final`, `ossl_gcm_one_shot`, then the same with `aes_gcm_initkey` first, so a caller that reaches a function through the table reaches the one whose contract follows.
--   - **Dispatch** (`publicOk "ossl_prov_aes_hw_gcm" hwGcmSpec`): `ossl_prov_aes_hw_gcm` returns the table `armv8_aes_gcm` when the capability word has `ARMV8_AES` and `ARMV8_PMULL`, and the table `aes_gcm` otherwise.
--   - **Every path** (`∃ PRep, ProvOk PRep`): there is a representation `PRep cpu pl ctx eb st` of the engine bytes of `PROV_AES_GCM_CTX` as a state $\langle key, iv, A, C \rangle$ such that, on every CPU reporting FP and Advanced SIMD, for every capability word $cap$ that claims only features the CPU has (`CapSound cpu cap`), every placement and every hook table with `EnvOk` (`memcpy`, `memset` meeting DeepMind's contracts): `armv8_aes_gcm_initkey` (on a CPU with AES) and `aes_gcm_initkey` key the engine from a 16-, 24- or 32-byte key at a nonzero address; `ossl_gcm_setiv` takes an IV of any length; `ossl_gcm_aad_update` appends AAD before any message; `generic_aes_gcm_cipher_update` writes the key stream $\mathrm{GCTR}_K(\mathrm{inc}_{32}(J_0), \cdot)$ at the message offset XORed with any piece of the message, within SP 800-38D's length limit and from an input not crossing address $2^{63}$ read as signed; `ossl_gcm_cipher_final` writes the 16-byte tag when encrypting and, when decrypting, returns 1 exactly when the first `taglen` bytes of the given tag equal those of `tagBlock`, `taglen` being the tag length the context holds (0 to 16); and `ossl_gcm_one_shot`, through either table, does these in one call. With `capSound_capOf_of_baseCpu`, the capability word start-up computes on such a CPU is one of these, and so is any `OPENSSL_armcap` value that claims only features the CPU has.
--
--   The source sentences: `cipher_aes_gcm_hw_armv8.inc`, lines 105–108: “`const PROV_GCM_HW *ossl_prov_aes_hw_gcm(size_t keybits)`”, “`return AES_PMULL_CAPABLE ? &armv8_aes_gcm : &aes_gcm;`”; `crypto/armcap.c`, line 66: “`void OPENSSL_cpuid_setup(void) __attribute__((constructor));`”; SP 800-38D, §7.1, p. 15: “Algorithm 4: GCM-AE$_K$(IV, P, A)”, and §7.2, p. 16: “Algorithm 5: GCM-AD$_K$(IV, C, A, T)”.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/armcap.c (OPENSSL_cpuid_setup) and the provider tables armv8_aes_gcm and aes_gcm (cipher_aes_gcm_hw_armv8.inc, cipher_aes_gcm_hw.c, ciphercommon_gcm_hw.c), against M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), Algorithms 4 and 5

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem allCpuOk :
    AllCpuOk := by
  sorry

end AesGcmDebianAll
